/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.MolecularEvolution.ToroidalDiffusionLaws
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Regressions for the angular cut, covariance, drift and WOU normalization convention. -/

open Matrix MeasureTheory
open scoped NNReal

namespace DomainsTest.Biology.MolecularEvolution.ToroidalDiffusions

open Domains.Biology.MolecularEvolution.ToroidalDiffusions

example : (principal (wrap (fun _ : Fin 1 => Real.pi))) 0 = -Real.pi := by
  have h : (fun _ : Fin 1 => Real.pi) = (fun _ : Fin 1 => -Real.pi) + turn (fun _ => 1) := by
    funext i
    simp [turn, anglePeriod]
    ring
  rw [h, wrap_add_turn]
  have hp := principal_mem (wrap (fun _ : Fin 1 => -Real.pi)) (0 : Fin 1)
  have he := congrFun (wrap_principal (wrap (fun _ : Fin 1 => -Real.pi))) (0 : Fin 1)
  change ((principal (wrap (fun _ : Fin 1 => -Real.pi)) 0 : ℝ) : AddCircle anglePeriod) =
    ((-Real.pi : ℝ) : AddCircle anglePeriod) at he
  have hd : -Real.pi + anglePeriod = Real.pi := by unfold anglePeriod; ring
  have ha : principal (wrap (fun _ : Fin 1 => -Real.pi)) 0 ∈
      Set.Ico (-Real.pi) (-Real.pi + anglePeriod) := by rw [hd]; exact hp
  have hb : -Real.pi ∈ Set.Ico (-Real.pi) (-Real.pi + anglePeriod) := by
    rw [hd]
    exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico ha hb).1 he

example : winding (fun _ : Fin 1 => Real.pi) 0 = 1 := by
  rw [winding_apply]
  rw [show Real.pi + Real.pi = 2 * Real.pi by ring, div_self (by positivity), Int.floor_one]

example : diffusionTensor (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = !![5, 2; 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diffusionTensor, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def f (x : Point (Fin 1)) : ℝ := Real.exp (2 * x 0)

private noncomputable def V (x : Point (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 3 + x 0

example : langevinDrift f V (0 : Point (Fin 1)) 0 = 7 / 2 := by
  norm_num [langevinDrift, f, V, axisDeriv, axisLine, Fin.sum_univ_one, Function.comp_def,
    Real.log_exp]

private noncomputable def scaledTensor (x : Point (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, Real.exp (2 * x 0)]

-- At the origin this determinant scale is one, but its first derivative is one.
-- The corrected two terms cancel, whereas the printed Eq. (5) gives −1.
example : riemannianDrift (fun _ => 1) (fun x : Point (Fin 2) => Real.exp (x 0))
    scaledTensor 0 0 = 0 ∧
    (∑ j, axisDeriv j (fun x => scaledTensor x 0 j / Real.exp (x 0)) 0) = -1 := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
  norm_num [riemannianDrift, scaledTensor, axisDeriv, axisLine, Fin.sum_univ_two,
    Real.log_exp, div_eq_mul_inv, ← Real.exp_neg, hd.deriv]

example : diffusionGenerator (fun _ => fun _ => 2) (fun _ => fun _ _ => 3)
    (fun x : Point (Fin 1) => x 0 ^ 2) (fun _ => 1) = 7 := by
  norm_num [diffusionGenerator, axisDeriv, axisLine, Fin.sum_univ_one, deriv_pow, deriv_const_add]

private theorem gaussianAtOrigin :
    gaussianDensity (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 1 / Real.sqrt (2 * Real.pi) := by
  simp [gaussianDensity, anglePeriod]

example : windingWeight (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => Real.pi) (fun _ => Real.pi) 0 =
    (1 / Real.sqrt (2 * Real.pi)) /
      wrappedDensity (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => Real.pi) (fun _ => Real.pi) := by
  have hz : turn (0 : Fin 1 → ℤ) = 0 := by funext i; simp [turn]
  simp only [windingWeight, sub_self, zero_add, hz, gaussianAtOrigin]

example (p : OUParameters (Fin 1)) (θ : Torus (Fin 1)) : wouLaw p 0 θ = Measure.dirac θ := by
  simp [wouLaw]

example (p : OUParameters (Fin 1)) : wrappedOUTransition p 1 p.mean p.mean =
    ∑' m : Fin 1 → ℤ,
      (gaussianDensity (stationaryCov p) (turn m) /
        wrappedDensity (stationaryCov p) p.mean p.mean) *
        ∑' k : Fin 1 → ℤ,
          gaussianDensity (transitionCov p 1) (turn k - attenuation p 1 *ᵥ turn m) := by
  unfold wrappedOUTransition
  apply tsum_congr
  intro m
  simp only [windingWeight, sub_self, zero_add, wrappedDensity, transitionMean, add_sub_cancel_left]
  congr 1
  apply tsum_congr
  intro k
  congr 1
  abel

end DomainsTest.Biology.MolecularEvolution.ToroidalDiffusions
