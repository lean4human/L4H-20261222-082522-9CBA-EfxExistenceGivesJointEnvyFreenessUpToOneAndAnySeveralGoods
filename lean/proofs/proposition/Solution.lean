import Target

open Finset

theorem wishpool_solution : wishpool_target_prop := by
  intro hexists k hk n m hn v hv
  obtain ⟨A, hA⟩ := hexists n m hn v hv
  have oneGood (i j : Fin n) {g : Fin m} (hg : g ∈ allocBundle A j) :
      goodsValue v i (allocBundle A j \ {g}) ≤ goodsValue v i (allocBundle A i) := by
    exact hA i j {g} (singleton_subset_iff.mpr hg)
      (by simp [Nat.min_eq_left (Nat.succ_le_of_lt (card_pos.mpr ⟨g, hg⟩))])
  refine ⟨A, ?_, ?_⟩
  · intro i j hj
    obtain ⟨g, hg⟩ := hj
    exact ⟨g, hg, oneGood i j hg⟩
  · intro i j D hD hCard
    by_cases hj : (allocBundle A j).Nonempty
    · have dPos : 0 < D.card := by
        rw [hCard]
        exact lt_min (by omega) (card_pos.mpr hj)
      obtain ⟨g, hg⟩ := card_pos.mp dPos
      have hs : allocBundle A j \ D ⊆ allocBundle A j \ {g} :=
        sdiff_subset_sdiff_right _ (singleton_subset_iff.mpr hg)
      exact (sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => hv i a)).trans
        (oneGood i j (hD hg))
    · simp only [not_nonempty_iff_eq_empty.mp hj, empty_sdiff, goodsValue, sum_empty]
      exact sum_nonneg (fun a _ => hv i a)
