/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.BoundedSecondPartials
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

open BoundedSecondPartials
open scoped NNReal

local notation "Plane" => (Fin 2 → ℝ)
private def cross (x : Plane) := x 0 * x 1
private def g (i : Fin 2) : Plane → ℝ := if i = 0 then (fun x => x 1) else (fun x => x 0)
private def H (i j : Fin 2) (_ : Plane) : ℝ := if i = j then 0 else 1
private def M (i j : Fin 2) : ℝ≥0 := if i = j then 0 else 1

private lemma first (i : Fin 2) (x : Plane) :
    HasLineDerivAt ℝ cross (g i x) x (Pi.single i 1) := by
  unfold cross
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).fun_mul
    (hasFDerivAt_apply (𝕜 := ℝ) 1 x)).hasLineDerivAt (Pi.single i (1 : ℝ))
  fin_cases i <;> simpa [g, Pi.single_apply, smul_eq_mul] using h

private lemma second (i j : Fin 2) (x : Plane) :
    HasLineDerivAt ℝ (g i) (H i j x) x (Pi.single j 1) := by
  fin_cases i
  · have h := (hasFDerivAt_apply (𝕜 := ℝ) 1 x).hasLineDerivAt (Pi.single j (1 : ℝ))
    fin_cases j <;> simpa [g, H, Pi.single_apply] using h
  · have h := (hasFDerivAt_apply (𝕜 := ℝ) 0 x).hasLineDerivAt (Pi.single j (1 : ℝ))
    fin_cases j <;> simpa [g, H, Pi.single_apply] using h

private lemma bound (i j : Fin 2) (x : Plane) : |H i j x| ≤ (M i j : ℝ) := by
  by_cases hij : i = j <;> simp [H, M, hij]

-- The textbook criterion accepts separate bounds, here zero for the pure partials and one
-- for the two mixed partials. The inputs are the actual iterated coordinate derivatives.
example : ContDiff ℝ 1 cross := by
  have he (i : Fin 2) : (fun p => lineDeriv ℝ cross p (Pi.single i 1)) = g i :=
    funext fun x => (first i x).lineDeriv
  apply contDiff_of_bounded_second_partials (fun i x => (first i x).lineDifferentiableAt)
  · intro i j x; rw [he]; exact (second i j x).lineDifferentiableAt
  · intro i j; refine ⟨M i j, fun x => ?_⟩
    rw [he, (second i j x).lineDeriv]; exact bound i j x

example : LipschitzWith 2 (fderiv ℝ cross) := by
  have h := lipschitz_fderiv first second bound
  norm_num [Fin.sum_univ_two, M] at h
  exact h

-- A pure coordinate step has no error; an oblique step with opposite signs attains the bound.
example (x : Plane) : cross (x + ![2, 0]) - cross x = fderiv ℝ cross x ![2, 0] ∧
    |cross (x + ![2, -3]) - cross x - fderiv ℝ cross x ![2, -3]| = 6 := by
  have h₀ := abs_linearization_error first second bound x ![2, 0]
  have h₁ := abs_linearization_error first second bound x ![2, -3]
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).fun_mul (hasFDerivAt_apply (𝕜 := ℝ) 1 x)).fderiv
  change fderiv ℝ cross x = _ at hd
  constructor
  · simpa [Fin.sum_univ_two, M, sub_eq_zero] using h₀
  · apply le_antisymm
    · norm_num [Fin.sum_univ_two, M] at h₁ ⊢
      exact h₁
    · rw [hd]
      apply le_abs.mpr; right
      simp only [cross, Pi.add_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Matrix.cons_val_zero]
      linarith only
