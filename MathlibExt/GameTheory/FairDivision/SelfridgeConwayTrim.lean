/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.SelfridgeConwayCuts
import Mathlib.MeasureTheory.Measure.Real

/-!
# Trimming the largest piece

The second step of the Selfridge–Conway protocol. A trimmer with valuation `W` looks at three
consecutive pieces `D.piece 0`, `D.piece 1`, `D.piece 2` with ordered endpoints in `[0, 1]`,
names a piece `k` it values most (`IsLargest`, ties allowed), and compares its value with the
larger value of the two other pieces, the runner-up value `runnerUp`.

* If piece `k` is strictly better than the runner-up, the trimmer cuts it with the
  Robertson–Webb query `cut(l, β)` from its left end `l` to the runner-up value `β`, keeping the
  cell from `l` to the cut point and setting aside the rest, `(z, r]`, as the trimmings.
* On a tie the trimmer does not trim: the trim point is the right end `r` of the piece and the
  trimmings `(r, r]` are empty (`trimmings_eq_empty_of_not_lt`).

Either way the trimmed piece is worth exactly the runner-up value to the trimmer
(`measureReal_trimmedPiece_self`), no piece is worth more to it
(`measureReal_trimmedPiece_le_runnerUp`), and whichever piece another agent takes first, one
of the two left is worth the runner-up value (`exists_ne_measureReal_trimmedPiece_eq`). The
trimmed pieces and the trimmings are pairwise disjoint, measurable, and together cover the
divided interval (`iUnion_trimmedPiece_union_trimmings`); nothing is discarded or counted
twice. For any valuation, the trimmed piece and the trimmings add up to the untrimmed piece
(`measureReal_trimmedPiece_add_trimmings`).

## References

* A. D. Procaccia, *Cake Cutting Algorithms*, in *Handbook of Computational Social Choice*,
  Cambridge University Press, 2016, Chapter 13, §13.3.3, pp. 315–316.
* S. J. Brams and A. D. Taylor, *An envy-free cake division protocol*, American Mathematical
  Monthly 102 (1995), 9–18.
-/

@[expose] public section

set_option autoImplicit false

open Function MeasureTheory Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb

namespace MathlibExt.GameTheory.FairDivision.SelfridgeConway

/-! ### Ranking three values -/

/-- `k` has a largest value among the three; other indices may tie with it. -/
def IsLargest (u : Fin 3 → ℝ) (k : Fin 3) : Prop :=
  ∀ m, u m ≤ u k

/-- The larger of the two values other than the `k`-th. The two other indices of `k` in
`Fin 3` are `k + 1` and `k + 2`. -/
noncomputable def runnerUp (u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  max (u (k + 1)) (u (k + 2))

-- Enumerate the two indices other than `k` in `Fin 3`.
theorem eq_add_one_or_eq_add_two_of_ne {k m : Fin 3} (h : m ≠ k) : m = k + 1 ∨ m = k + 2 := by
  revert k m
  decide

theorem add_one_ne_self (k : Fin 3) : k + 1 ≠ k := by
  revert k
  decide

theorem add_two_ne_self (k : Fin 3) : k + 2 ≠ k := by
  revert k
  decide

/-- Every value other than the `k`-th is at most the runner-up value. -/
theorem le_runnerUp (u : Fin 3 → ℝ) {k m : Fin 3} (h : m ≠ k) : u m ≤ runnerUp u k := by
  rcases eq_add_one_or_eq_add_two_of_ne h with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The runner-up value does not exceed a largest value. -/
theorem runnerUp_le (u : Fin 3 → ℝ) {k : Fin 3} (hk : IsLargest u k) : runnerUp u k ≤ u k :=
  max_le (hk _) (hk _)

/-- The runner-up value is attained at an index other than `k`. -/
theorem exists_ne_eq_runnerUp (u : Fin 3 → ℝ) (k : Fin 3) : ∃ m, m ≠ k ∧ u m = runnerUp u k := by
  rcases max_choice (u (k + 1)) (u (k + 2)) with h | h
  · exact ⟨k + 1, add_one_ne_self k, h.symm⟩
  · exact ⟨k + 2, add_two_ne_self k, h.symm⟩

/-! ### The trim -/

/-- The values of the three pieces of `D` to `W`. -/
noncomputable def pieceValues (W : RWValuation) (D : ThreePieces) : Fin 3 → ℝ :=
  fun m => W.measure.real (D.piece m)

/-- The trim coordinate for piece `k`: `W.cutFrom` from its left end to the runner-up value
when `k` is strictly better than the runner-up, and its right end otherwise. -/
noncomputable def trimPoint (W : RWValuation) (D : ThreePieces) (k : Fin 3) : ℝ :=
  if runnerUp (pieceValues W D) k < pieceValues W D k then
    W.cutFrom (D.left k) (runnerUp (pieceValues W D) k)
  else D.right k

/-- The pieces after trimming piece `k` at `z`: piece `k` becomes the cell from its left end to
`z`, and the other two pieces are unchanged. -/
def trimmedPiece (D : ThreePieces) (k : Fin 3) (z : ℝ) : Fin 3 → Set ℝ :=
  fun m => if m = k then cell (D.closed k) (D.left k) z else D.piece m

/-- The trimmings of piece `k` cut at `z`: the part `(z, r]` of piece `k` beyond `z`. -/
def trimmings (D : ThreePieces) (k : Fin 3) (z : ℝ) : Set ℝ :=
  Ioc z (D.right k)

section Geometry

variable {D : ThreePieces} {k : Fin 3} {z : ℝ}

theorem trimmedPiece_self (D : ThreePieces) (k : Fin 3) (z : ℝ) :
    trimmedPiece D k z k = cell (D.closed k) (D.left k) z := by
  simp [trimmedPiece]

theorem trimmedPiece_of_ne (D : ThreePieces) {k m : Fin 3} (z : ℝ) (h : m ≠ k) :
    trimmedPiece D k z m = D.piece m := by
  simp [trimmedPiece, h]

/-- Cutting at the right end leaves every piece unchanged. -/
theorem trimmedPiece_right (D : ThreePieces) (k : Fin 3) :
    trimmedPiece D k (D.right k) = D.piece := by
  funext m
  by_cases h : m = k
  · subst h
    rw [trimmedPiece_self]
    rfl
  · exact trimmedPiece_of_ne D _ h

/-- Cutting at the right end leaves no trimmings. -/
theorem trimmings_right (D : ThreePieces) (k : Fin 3) : trimmings D k (D.right k) = ∅ :=
  Ioc_self _

theorem measurableSet_trimmedPiece (D : ThreePieces) (k : Fin 3) (z : ℝ) (m : Fin 3) :
    MeasurableSet (trimmedPiece D k z m) := by
  unfold trimmedPiece
  split_ifs
  · exact measurableSet_cell _ _ _
  · exact D.measurableSet_piece m

theorem measurableSet_trimmings (D : ThreePieces) (k : Fin 3) (z : ℝ) :
    MeasurableSet (trimmings D k z) :=
  measurableSet_Ioc

/-- If `z` is at most the right endpoint of piece `k`, each trimmed piece is contained in
its original piece. -/
theorem trimmedPiece_subset_piece (hz : z ≤ D.right k) (m : Fin 3) :
    trimmedPiece D k z m ⊆ D.piece m := by
  by_cases h : m = k
  · subst h
    rw [trimmedPiece_self]
    exact cell_subset_cell _ hz
  · rw [trimmedPiece_of_ne D z h]

/-- If `z` is at least the left endpoint of piece `k`, its trimmings lie in that piece. -/
theorem trimmings_subset_piece (hz : D.left k ≤ z) : trimmings D k z ⊆ D.piece k :=
  (Ioc_subset_Ioc_left hz).trans (Ioc_subset_cell _ _ _)

/-- If `z` is between the endpoints of piece `k`, inclusive, the trimmed piece and its
trimmings have union equal to the original piece. -/
theorem trimmedPiece_self_union_trimmings (hz : D.left k ≤ z) (hz' : z ≤ D.right k) :
    trimmedPiece D k z k ∪ trimmings D k z = D.piece k := by
  rw [trimmedPiece_self]
  exact cell_union_Ioc _ hz hz'

theorem pairwise_disjoint_trimmedPiece (h12 : D.x₁ ≤ D.x₂) (hz : z ≤ D.right k) :
    Pairwise (Disjoint on trimmedPiece D k z) := by
  intro i j hij
  exact ((ThreePieces.pairwise_disjoint_piece h12 hij).mono_left
    (trimmedPiece_subset_piece hz i)).mono_right (trimmedPiece_subset_piece hz j)

/-- If the two middle endpoints are ordered and `z` is at least the left endpoint of piece
`k`, no trimmed piece meets the trimmings. -/
theorem disjoint_trimmedPiece_trimmings (h12 : D.x₁ ≤ D.x₂) (hz : D.left k ≤ z) (m : Fin 3) :
    Disjoint (trimmedPiece D k z m) (trimmings D k z) := by
  by_cases h : m = k
  · subst h
    rw [trimmedPiece_self]
    exact disjoint_cell_Ioc _ _ _ _
  · rw [trimmedPiece_of_ne D z h]
    exact (ThreePieces.pairwise_disjoint_piece h12 h).mono_right (trimmings_subset_piece hz)

/-- For ordered pieces and `z` between the endpoints of piece `k`, inclusive, the three
trimmed pieces and the trimmings cover the divided interval. -/
theorem iUnion_trimmedPiece_union_trimmings (hD : D.IsOrdered) (hz : D.left k ≤ z)
    (hz' : z ≤ D.right k) : (⋃ m, trimmedPiece D k z m) ∪ trimmings D k z = D.whole := by
  rw [← ThreePieces.iUnion_piece hD]
  apply Subset.antisymm
  · refine union_subset (iUnion_mono (trimmedPiece_subset_piece hz')) ?_
    exact (trimmings_subset_piece hz).trans (subset_iUnion _ k)
  · refine iUnion_subset fun m => ?_
    by_cases h : m = k
    · subst h
      rw [← trimmedPiece_self_union_trimmings hz hz']
      exact union_subset_union_left _ (subset_iUnion (trimmedPiece D m z) m)
    · rw [← trimmedPiece_of_ne D z h]
      exact (subset_iUnion (trimmedPiece D k z) m).trans subset_union_left

/-- If `z` is between the endpoints of piece `k`, inclusive, any valuation gives the
trimmed piece and its trimmings values that sum to the original value of `k`. -/
theorem measureReal_trimmedPiece_add_trimmings (V : RWValuation) (hz : D.left k ≤ z)
    (hz' : z ≤ D.right k) :
    V.measure.real (trimmedPiece D k z k) + V.measure.real (trimmings D k z) =
      V.measure.real (D.piece k) := by
  have := V.probability
  have hdisj : Disjoint (trimmedPiece D k z k) (trimmings D k z) := by
    rw [trimmedPiece_self]
    exact disjoint_cell_Ioc _ _ _ _
  rw [← measureReal_union hdisj (measurableSet_trimmings D k z),
    trimmedPiece_self_union_trimmings hz hz']

end Geometry

/-! ### Values of the trimmed pieces to the trimmer -/

section Trimmer

variable (W : RWValuation) {D : ThreePieces} {k : Fin 3}

theorem pieceValues_eq (D : ThreePieces) (m : Fin 3) :
    pieceValues W D m = W.eval (D.left m) (D.right m) :=
  ThreePieces.measureReal_piece W D m

theorem runnerUp_nonneg (D : ThreePieces) (k : Fin 3) : 0 ≤ runnerUp (pieceValues W D) k :=
  le_max_of_le_left measureReal_nonneg

/-- For pieces with ordered endpoints in `[0, 1]`, if `k` has largest value for `W`, its
trim coordinate lies between its endpoints, inclusive. -/
theorem trimPoint_mem (hD : D.IsOrdered) (h0 : 0 ≤ D.x₀) (h1 : D.x₃ ≤ 1)
    (hk : IsLargest (pieceValues W D) k) :
    D.left k ≤ trimPoint W D k ∧ trimPoint W D k ≤ D.right k := by
  unfold trimPoint
  split_ifs with hlt
  · have hβ := runnerUp_le _ hk
    rw [pieceValues_eq] at hβ
    obtain ⟨ha, hb, -⟩ := W.cutFrom_spec_of_le (h0.trans (ThreePieces.x₀_le_left hD k))
      (ThreePieces.left_le_right hD k) ((ThreePieces.right_le_x₃ hD k).trans h1)
      (runnerUp_nonneg W D k) hβ
    exact ⟨ha, hb⟩
  · exact ⟨ThreePieces.left_le_right hD k, le_rfl⟩

/-- For pieces with ordered endpoints in `[0, 1]`, if `k` has largest value for `W`, the
evaluation from its left endpoint to the trim coordinate equals the runner-up value. -/
theorem eval_trimPoint (hD : D.IsOrdered) (h0 : 0 ≤ D.x₀) (h1 : D.x₃ ≤ 1)
    (hk : IsLargest (pieceValues W D) k) :
    W.eval (D.left k) (trimPoint W D k) = runnerUp (pieceValues W D) k := by
  have hβ := runnerUp_le _ hk
  unfold trimPoint
  split_ifs with hlt
  · rw [pieceValues_eq] at hβ
    exact (W.cutFrom_spec_of_le (h0.trans (ThreePieces.x₀_le_left hD k))
      (ThreePieces.left_le_right hD k) ((ThreePieces.right_le_x₃ hD k).trans h1)
      (runnerUp_nonneg W D k) hβ).2.2
  · rw [← pieceValues_eq]
    exact le_antisymm (not_lt.mp hlt) hβ

/-- **No trim on a tie.** If piece `k` is not strictly better than the runner-up, the trim point
is the right end of piece `k`. -/
theorem trimPoint_of_not_lt (D : ThreePieces) (k : Fin 3)
    (h : ¬ runnerUp (pieceValues W D) k < pieceValues W D k) :
    trimPoint W D k = D.right k := by
  unfold trimPoint
  exact ite_eq_right h

/-- If piece `k` is worth no more than the runner-up to `W`, its trimmings are empty. -/
theorem trimmings_eq_empty_of_not_lt (D : ThreePieces) (k : Fin 3)
    (h : ¬ runnerUp (pieceValues W D) k < pieceValues W D k) :
    trimmings D k (trimPoint W D k) = ∅ := by
  rw [trimPoint_of_not_lt W D k h]
  exact trimmings_right D k

/-- If piece `k` is worth no more than the runner-up to `W`, every piece is unchanged. -/
theorem trimmedPiece_eq_piece_of_not_lt (D : ThreePieces) (k : Fin 3)
    (h : ¬ runnerUp (pieceValues W D) k < pieceValues W D k) :
    trimmedPiece D k (trimPoint W D k) = D.piece := by
  rw [trimPoint_of_not_lt W D k h]
  exact trimmedPiece_right D k

/-- For pieces with ordered endpoints in `[0, 1]`, if `k` has largest value for `W`, the
trimmed piece `k` is worth exactly the runner-up value to `W`. -/
theorem measureReal_trimmedPiece_self (hD : D.IsOrdered) (h0 : 0 ≤ D.x₀) (h1 : D.x₃ ≤ 1)
    (hk : IsLargest (pieceValues W D) k) :
    W.measure.real (trimmedPiece D k (trimPoint W D k) k) = runnerUp (pieceValues W D) k := by
  rw [trimmedPiece_self, measureReal_cell]
  exact eval_trimPoint W hD h0 h1 hk

/-- For pieces with ordered endpoints in `[0, 1]`, if `k` has largest value for `W`, none
of the three pieces after trimming `k` is worth more than the runner-up value to `W`. -/
theorem measureReal_trimmedPiece_le_runnerUp (hD : D.IsOrdered) (h0 : 0 ≤ D.x₀)
    (h1 : D.x₃ ≤ 1) (hk : IsLargest (pieceValues W D) k) (m : Fin 3) :
    W.measure.real (trimmedPiece D k (trimPoint W D k) m) ≤ runnerUp (pieceValues W D) k := by
  by_cases h : m = k
  · subst h
    exact (measureReal_trimmedPiece_self W hD h0 h1 hk).le
  · rw [trimmedPiece_of_ne D _ h]
    exact le_runnerUp (pieceValues W D) h

/-- For pieces with ordered endpoints in `[0, 1]`, if `k` has largest value for `W`, then
after trimming `k`, whichever piece `x` is taken, some other piece is worth the runner-up value
to `W`. -/
theorem exists_ne_measureReal_trimmedPiece_eq (hD : D.IsOrdered) (h0 : 0 ≤ D.x₀)
    (h1 : D.x₃ ≤ 1) (hk : IsLargest (pieceValues W D) k) (x : Fin 3) :
    ∃ m, m ≠ x ∧
      W.measure.real (trimmedPiece D k (trimPoint W D k) m) = runnerUp (pieceValues W D) k := by
  by_cases hx : x = k
  · subst hx
    obtain ⟨m, hm, hv⟩ := exists_ne_eq_runnerUp (pieceValues W D) x
    refine ⟨m, hm, ?_⟩
    rw [trimmedPiece_of_ne D _ hm]
    exact hv
  · exact ⟨k, Ne.symm hx, measureReal_trimmedPiece_self W hD h0 h1 hk⟩

end Trimmer

end MathlibExt.GameTheory.FairDivision.SelfridgeConway
