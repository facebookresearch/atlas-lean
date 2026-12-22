/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.PathWalkSmith
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Tests for the Smith form of the path walk matrix

Starting from the all-ones column, apply the actual adjacency matrix of the path to compute
`W₄` and `W₅`. Their repeated rows and leading minors give independent rank checks. For
`W₄`, explicit integer units realize the Smith form, while the rank modulo two rules out
`diag(1, 2, 0, 0)` even after arbitrary invertible integer row and column operations.
-/

open Matrix SimpleGraph

namespace SimpleGraph.PathWalkTest

private noncomputable def counts (n t : ℕ) : Fin n → ℤ :=
  ((pathGraph n).adjMatrix ℤ ^ t) *ᵥ (fun _ ↦ 1)

private theorem counts_zero (n : ℕ) : counts n 0 = fun _ ↦ 1 := by
  simp [counts]

private theorem counts_succ (n t : ℕ) :
    counts n (t + 1) = (pathGraph n).adjMatrix ℤ *ᵥ counts n t := by
  rw [counts, pow_succ', ← Matrix.mulVec_mulVec, counts]

private theorem step_four {t : ℕ} {a b : ℤ} (h : counts 4 t = ![a, b, b, a]) :
    counts 4 (t + 1) = ![b, a + b, a + b, b] := by
  rw [counts_succ, h]
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, pathGraph_adj,
    add_comm]

private theorem step_five {t : ℕ} {a b c : ℤ} (h : counts 5 t = ![a, b, c, b, a]) :
    counts 5 (t + 1) = ![b, a + c, b + b, a + c, b] := by
  rw [counts_succ, h]
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, adjMatrix_apply, pathGraph_adj,
    add_comm]

private theorem walk_four : pathWalkMatrix 4 =
    !![1, 1, 2, 3; 1, 2, 3, 5; 1, 2, 3, 5; 1, 1, 2, 3] := by
  have h₀ : counts 4 0 = ![1, 1, 1, 1] := by
    rw [counts_zero]; funext i; fin_cases i <;> rfl
  have h₁ := step_four h₀
  have h₂ := step_four h₁
  have h₃ := step_four h₂
  ext i j
  fin_cases j
  · exact (congrFun h₀ i).trans (by fin_cases i <;> rfl)
  · exact (congrFun h₁ i).trans (by fin_cases i <;> rfl)
  · exact (congrFun h₂ i).trans (by fin_cases i <;> rfl)
  · exact (congrFun h₃ i).trans (by fin_cases i <;> rfl)

private theorem walk_five : pathWalkMatrix 5 =
    !![1, 1, 2, 3, 6; 1, 2, 3, 6, 9; 1, 2, 4, 6, 12; 1, 2, 3, 6, 9; 1, 1, 2, 3, 6] := by
  have h₀ : counts 5 0 = ![1, 1, 1, 1, 1] := by
    rw [counts_zero]; funext i; fin_cases i <;> rfl
  have h₁ := step_five h₀
  have h₂ := step_five h₁
  have h₃ := step_five h₂
  have h₄ := step_five h₃
  ext i j
  fin_cases j
  · exact (congrFun h₀ i).trans (by fin_cases i <;> rfl)
  · exact (congrFun h₁ i).trans (by fin_cases i <;> rfl)
  · exact (congrFun h₂ i).trans (by fin_cases i <;> rfl)
  · exact (congrFun h₃ i).trans (by fin_cases i <;> rfl)
  · exact (congrFun h₄ i).trans (by fin_cases i <;> rfl)

private theorem walk_one : pathWalkMatrix 1 = !![1] := by
  ext i j
  fin_cases i; fin_cases j
  exact congrFun (counts_zero 1) 0

example : ((pathWalkMatrix 1).map (Int.castRingHom ℚ)).rank = 1 := by
  have h : (pathWalkMatrix 1).map (Int.castRingHom ℚ) = 1 := by
    rw [walk_one]
    ext i j
    fin_cases i; fin_cases j; rfl
  rw [h, Matrix.rank_one, Fintype.card_fin]

example (i : Fin 4) : pathWalkMatrix 4 i.rev = pathWalkMatrix 4 i := by
  rw [walk_four]; fin_cases i <;> rfl

example (i : Fin 5) : pathWalkMatrix 5 i.rev = pathWalkMatrix 5 i := by
  rw [walk_five]; fin_cases i <;> rfl

private theorem det_four : ((pathWalkMatrix 4).submatrix ![0, 1] ![0, 1]).det = 1 := by
  rw [walk_four]
  change (!![1, 1; 1, 2] : Matrix _ _ ℤ).det = 1
  rw [det_fin_two]; rfl

private theorem det_five : ((pathWalkMatrix 5).submatrix ![0, 1, 2] ![0, 1, 2]).det = 1 := by
  rw [walk_five]
  change (!![1, 1, 2; 1, 2, 3; 1, 2, 4] : Matrix _ _ ℤ).det = 1
  rw [det_fin_three]; rfl

/-- A unit minor gives the lower bound; repetition of the selected rows gives the upper bound. -/
private theorem rank_of_fold (K : Type*) [Field K] {n k : ℕ} (W : Matrix (Fin n) (Fin n) ℤ)
    (incl : Fin k → Fin n) (fold : Fin n → Fin k) (hrow : ∀ i, W i = W (incl (fold i)))
    (hdet : (W.submatrix incl incl).det = 1) : (W.map (Int.castRingHom K)).rank = k := by
  let f := Int.castRingHom K
  let topRows := (W.map f).submatrix incl id
  apply le_antisymm
  · have he : W.map f = topRows.submatrix fold id := by
      ext i j
      exact congrArg f (congrFun (hrow i) j)
    calc
      (W.map f).rank = (topRows.submatrix fold id).rank := congrArg Matrix.rank he
      _ ≤ topRows.rank := rank_submatrix_le ..
      _ ≤ k := Matrix.rank_le_height _
  · have hd : ((W.map f).submatrix incl incl).det = 1 := by
      rw [← f.map_det_submatrix, hdet, map_one]
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (hd ▸ isUnit_one)
    simpa only [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] using
      (W.map f).rank_submatrix_le incl incl

private theorem rank_four (K : Type*) [Field K] :
    ((pathWalkMatrix 4).map (Int.castRingHom K)).rank = 2 := by
  apply rank_of_fold K _ ![0, 1] ![0, 1, 1, 0] _ det_four
  intro i
  rw [walk_four]; fin_cases i <;> rfl

example : ((pathWalkMatrix 4).map (Int.castRingHom ℚ)).rank = 2 := rank_four ℚ

private theorem rank_five : ((pathWalkMatrix 5).map (Int.castRingHom ℚ)).rank = 3 := by
  apply rank_of_fold ℚ _ ![0, 1, 2] ![0, 1, 2, 1, 0] _ det_five
  intro i
  rw [walk_five]; fin_cases i <;> rfl

example : ((pathWalkMatrix 5).map (Int.castRingHom ℚ)).rank ≠ 5 / 2 := by
  rw [rank_five]; decide

/-- Reduction modulo two preserves the units but kills the second proposed Smith entry. -/
private theorem not_equivalent_double : ¬ ∃ U V : Matrix.GeneralLinearGroup (Fin 4) ℤ,
    U.val * pathWalkMatrix 4 * V.val = diagonal ![1, 2, 0, 0] := by
  rintro ⟨U, V, he⟩
  let f : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    (Int.castRingHom (ZMod 2)).mapMatrix
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (U.isUnit.map f)
  have hv := (Matrix.isUnit_iff_isUnit_det _).mp (V.isUnit.map f)
  have hr := congrArg (fun M ↦ (f M).rank) he
  simp only [map_mul, rank_mul_eq_left_of_isUnit_det _ _ hv,
    rank_mul_eq_right_of_isUnit_det _ _ hu] at hr
  have hbad : f (diagonal ![1, 2, 0, 0]) = diagonal (![1, 0, 0, 0] : Fin 4 → ZMod 2) := by
    change (diagonal _).map (Int.castRingHom (ZMod 2)) = _
    rw [diagonal_map (map_zero _)]
    congr 1
    funext i; fin_cases i <;> rfl
  rw [hbad, rank_diagonal] at hr
  have hone : Fintype.card {i : Fin 4 // (![1, 0, 0, 0] : Fin 4 → ZMod 2) i ≠ 0} = 1 := by decide
  have htwo : (f (pathWalkMatrix 4)).rank = 2 := rank_four (ZMod 2)
  omega

/-- Normalize the top two rows and subtract their originals from their mirrors. -/
private def rowUnit : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  let U : Matrix (Fin 4) (Fin 4) ℤ := !![2, -1, 0, 0; -1, 1, 0, 0; 0, -1, 1, 0; -1, 0, 0, 1]
  let S : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 0, 0; 1, 2, 0, 0; 1, 2, 1, 0; 1, 1, 0, 1]
  have h : U * S = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> rfl
  ⟨U, S, h, mul_eq_one_comm.mp h⟩

/-- Clear the last two columns using the first two as pivots. -/
private def colUnit : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  let V : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, -1, -1; 0, 1, -1, -2; 0, 0, 1, 0; 0, 0, 0, 1]
  let T : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 1, 1; 0, 1, 1, 2; 0, 0, 1, 0; 0, 0, 0, 1]
  have h : V * T = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> rfl
  ⟨V, T, h, mul_eq_one_comm.mp h⟩

example : rowUnit.val * pathWalkMatrix 4 * colUnit.val = diagonal ![1, 1, 0, 0] := by
  have he : rowUnit.val * pathWalkMatrix 4 =
      !![1, 0, 1, 1; 0, 1, 1, 2; 0, 0, 0, 0; 0, 0, 0, 0] := by
    rw [walk_four]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> rfl

/- Specialize the public theorems separately from the independent computations above. -/
example : ∃ U V : Matrix.GeneralLinearGroup (Fin 5) ℤ,
    U.val * pathWalkMatrix 5 * V.val = diagonal ![1, 1, 1, 0, 0] := by
  obtain ⟨U, V, he⟩ := PathWalk.smith_pathWalkMatrix 5
  refine ⟨U, V, he.trans ?_⟩
  congr 1
  funext i; fin_cases i <;> rfl

example : ∃ U V : Matrix.GeneralLinearGroup (Fin 0) ℤ, U.val * pathWalkMatrix 0 * V.val = 0 := by
  obtain ⟨U, V, he⟩ := PathWalk.smith_pathWalkMatrix 0
  refine ⟨U, V, he.trans ?_⟩
  ext i; exact Fin.elim0 i

example : ((pathWalkMatrix 5).map (Int.castRingHom (ZMod 2))).rank = 3 :=
  PathWalk.rank_pathWalkMatrix (ZMod 2) 5

example : ((pathWalkMatrix 0).map (Int.castRingHom ℚ)).rank = 0 := PathWalk.rank_pathWalkMatrix ℚ 0

end SimpleGraph.PathWalkTest
