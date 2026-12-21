/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MeanTournamentDeterminant
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormDet

/-!
# The tournament determinant in orders two and four

The six independent bits at order four are the upper triangle in the order
`01, 02, 03, 12, 13, 23`. We evaluate the determinant symbolically once,
then count only assignments of these six bits, not all Boolean matrices.
-/

namespace TournamentMean.Examples

open Matrix Finset
open MathlibExt.GraphTheory.TournamentScoreSequenceWanted (IsTournament)

private abbrev Tour (n : ℕ) := {T : Fin n → Fin n → Bool // IsTournament T}

private def seidel {n : ℕ} (T : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦ if i = j then 0 else if T i j then 1 else -1

private def signBit (b : Bool) : ℚ := if b then 1 else -1

private noncomputable def avg {α : Type*} [Fintype α] (f : α → ℚ) : ℚ := (∑ a, f a) / Fintype.card α

private abbrev SixEdges := Bool × Bool × Bool × Bool × Bool × Bool

private def fourArcs : SixEdges → Matrix (Fin 4) (Fin 4) Bool
  | ⟨a, b, c, d, e, f⟩ => !![false, a, b, c; !a, false, d, e;
      !b, !d, false, f; !c, !e, !f, false]

private lemma fourArcs_valid (s : SixEdges) : IsTournament (fourArcs s) := by
  obtain ⟨a, b, c, d, e, f⟩ := s
  constructor
  · intro i; fin_cases i <;> rfl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact Bool.not_ne_self _
      | exact Ne.symm (Bool.not_ne_self _)

private def fourTourEquiv : SixEdges ≃ Tour 4 where
  toFun s := ⟨fourArcs s, fourArcs_valid s⟩
  invFun T := (T.val 0 1, T.val 0 2, T.val 0 3, T.val 1 2, T.val 1 3, T.val 2 3)
  left_inv _ := rfl
  right_inv T := by
    apply Subtype.ext
    funext i j
    have rev (i j : Fin 4) (h : i ≠ j) : (!T.val i j) = T.val j i := by
      have hn := T.property.2 i j h
      cases ha : T.val i j <;> cases hb : T.val j i <;> simp_all
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (T.property.1 _).symm
      | exact rev _ _ (by decide)

private def fourSkew (a b c d e f : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]

private lemma fourSkew_det (a b c d e f : ℚ) :
    (fourSkew a b c d e f).det = (a * f - b * e + c * d) ^ 2 := by
  unfold fourSkew
  eval_det
  ring

private lemma signBit_complement (b : Bool) : signBit (!b) = -signBit b := by
  cases b <;> decide

private def fourPf : SixEdges → ℚ
  | ⟨a, b, c, d, e, f⟩ => signBit a * signBit f - signBit b * signBit e + signBit c * signBit d

private lemma det_fourArcs (s : SixEdges) : (seidel (fourArcs s)).det = fourPf s ^ 2 := by
  obtain ⟨a, b, c, d, e, f⟩ := s
  have hm : seidel (fourArcs (a, b, c, d, e, f)) =
      fourSkew (signBit a) (signBit b) (signBit c) (signBit d) (signBit e) (signBit f) := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact signBit_complement _
  rw [hm, fourSkew_det]
  rfl

private lemma card_det_four_eq (r : ℚ) :
    (univ.filter (fun T : Tour 4 ↦ (seidel T.val).det = r)).card =
      (univ.filter (fun s : SixEdges ↦ fourPf s ^ 2 = r)).card := by
  symm
  apply Finset.card_equiv fourTourEquiv
  intro s
  simp only [mem_filter, mem_univ, true_and]
  change _ ↔ (seidel (fourArcs s)).det = r
  rw [det_fourArcs]

/- Exactly sixteen of the sixty-four labelled tournaments have determinant nine. -/
private theorem card_det_nine_four :
    (univ.filter (fun T : Tour 4 ↦ (seidel T.val).det = 9)).card = 16 := by
  rw [card_det_four_eq]
  decide +kernel

/- The other forty-eight labelled tournaments have determinant one. -/
private theorem card_det_one_four :
    (univ.filter (fun T : Tour 4 ↦ (seidel T.val).det = 1)).card = 48 := by
  rw [card_det_four_eq]
  decide +kernel

/- Six independent match outcomes give exactly sixty-four labelled tournaments. -/
private theorem card_tour_four : Fintype.card (Tour 4) = 64 := by
  rw [← Fintype.card_congr fourTourEquiv]
  decide

/- The sum over all labelled four-vertex tournaments is 192. -/
private theorem sum_det_four : (∑ T : Tour 4, (seidel T.val).det) = 192 := by
  rw [← fourTourEquiv.sum_comp (fun T : Tour 4 ↦ (seidel T.val).det)]
  change (∑ s : SixEdges, (seidel (fourArcs s)).det) = 192
  simp only [det_fourArcs]
  decide +kernel

/- The uniform mean of the four-vertex determinants is three. -/
private theorem avg_det_four : avg (fun T : Tour 4 ↦ (seidel T.val).det) = 3 := by
  norm_num [avg, sum_det_four, card_tour_four]

/- In contrast, concentrating on a fixed total order gives determinant one,
regardless of the labelling of the four vertices. -/
private theorem det_transitive_four (e : Equiv.Perm (Fin 4)) :
    (seidel (fun i j ↦ decide (e i < e j))).det = 1 := by
  let s : SixEdges := (true, true, true, true, true, true)
  have harcs : (fun i j : Fin 4 ↦ decide (i < j)) = fourArcs s := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  have hm : seidel (fun i j ↦ decide (e i < e j)) =
      (seidel (fun i j : Fin 4 ↦ decide (i < j))).submatrix e e := by
    ext i j
    simp [seidel, e.injective.eq_iff]
  rw [hm, Matrix.det_submatrix_equiv_self, harcs, det_fourArcs]
  norm_num [s, fourPf, signBit]

/- Any normalized weighting of total orders has mean one, not the uniform
mean of three on all tournaments. This includes a point mass at one order. -/
private theorem weighted_det_transitive_four (w : Equiv.Perm (Fin 4) → ℚ) (hw : ∑ e, w e = 1) :
    (∑ e, w e * (seidel (fun i j ↦ decide (e i < e j))).det) = 1 := by
  simpa only [det_transitive_four, mul_one] using hw

/- With only one match, either orientation gives determinant one. -/
private theorem det_tour_two (T : Tour 2) : (seidel T.val).det = 1 := by
  have hn := T.property.2 (0 : Fin 2) 1 (by decide)
  rw [Matrix.det_fin_two]
  cases ha : T.val 0 1 <;> cases hb : T.val 1 0 <;> simp_all [seidel]

/- The uniform mean on two vertices is therefore one as well. -/
private theorem avg_det_two : avg (fun T : Tour 2 ↦ (seidel T.val).det) = 1 := by
  have : Nonempty (Tour 2) := ⟨⟨fun i j ↦ decide (i < j), by decide +kernel⟩⟩
  simp [avg, det_tour_two, Fintype.card_ne_zero]

-- The public formula gives the order-six mean without enumerating its 32768 tournaments.
example : (∑ T : Tour 6, (seidel T.val).det) / 32768 = 15 := by
  have h := (TournamentMean.mean_seidel_det (n := 6) (by decide)).2
  change (∑ T : Tour 6, (seidel T.val).det) / 2 ^ (6 : ℕ).choose 2 = _ at h
  norm_num [Nat.choose, Nat.doubleFactorial] at h
  exact h

-- The public count of labelled tournaments on six vertices.
example : Fintype.card {T : Fin 6 → Fin 6 → Bool // IsTournament T} = 32768 :=
  (TournamentMean.mean_seidel_det (n := 6) (by decide)).1

end TournamentMean.Examples
