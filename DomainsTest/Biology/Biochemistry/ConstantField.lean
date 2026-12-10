/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.ConstantField
import Mathlib.Tactic.NormNum

/-!
# Constant-field boundary-value tests

Concrete affine and exponential profiles exercise flux determination and uniqueness on a
positive-width slab with positive diffusion. Further examples check continuity, positivity,
reflection and the algebraic identity of the Bernoulli factor.

Source: generalising O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field
equation' in membrane ion transport", Journal of General Physiology 149(10) (2017), 911–920,
https://doi.org/10.1085/jgp.201711839, Appendix A, equations (A2)–(A8), which derive the flux
formula for nonzero reduced voltage, and "The Goldman current equation", equations
(13a)–(14), which combine the cation and anion currents.
-/

namespace DomainsTest.Biology.Biochemistry.ConstantField

open WantedExt.Biology.ConstantFieldWanted
open MathlibExt.Biology.Biophysics.HodgkinHuxley (vtrap)

example : Continuous vtrap := constant_field_boundary_value.1

example : 0 < vtrap (-1) := constant_field_boundary_value.2.1 (-1)

example : vtrap (-1) = Real.exp 1 * vtrap 1 :=
  constant_field_boundary_value.2.2.1 1

example : -vtrap 1 * (4 * Real.exp 1 - 2) =
    vtrap (-1) * (2 * Real.exp (-1) - 4) := by
  simpa using constant_field_boundary_value.2.2.2.1 (-1) 4 2

private theorem zero_flux :
    (3 / 2 : ℝ) * vtrap 0 * (4 * Real.exp 0 - 2) = 3 := by
  norm_num [vtrap]

private theorem affine_solution : IsSlabSolution 2 3 0 4 2 3 (fun x => 4 - x) := by
  refine ⟨(contDiff_const.sub contDiff_id).contDiffOn, ?_, by norm_num, by norm_num⟩
  intro x hx
  have hd : HasDerivAt (fun y : ℝ => 4 - y) (-1) x := (hasDerivAt_id x).const_sub 4
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2) x hx)]
  norm_num

example (c : ℝ → ℝ) (J : ℝ) (hc : IsSlabSolution 2 3 0 4 2 J c) : J = 3 := by
  simpa only [zero_flux] using
    (constant_field_boundary_value.2.2.2.2 2 3 0 4 2 (by norm_num) (by norm_num)).1 c J hc

example : ∃ c : ℝ → ℝ, IsSlabSolution 2 3 0 4 2 3 c ∧
    ∀ c' : ℝ → ℝ, IsSlabSolution 2 3 0 4 2 3 c' →
      Set.EqOn c' c (Set.Icc 0 2) := by
  simpa only [zero_flux] using
    (constant_field_boundary_value.2.2.2.2 2 3 0 4 2 (by norm_num) (by norm_num)).2

example (c : ℝ → ℝ) (hc : IsSlabSolution 2 3 0 4 2 3 c) :
    Set.EqOn c (fun x => 4 - x) (Set.Icc 0 2) := by
  obtain ⟨p, _, hu⟩ : ∃ p : ℝ → ℝ, IsSlabSolution 2 3 0 4 2 3 p ∧
      ∀ c' : ℝ → ℝ, IsSlabSolution 2 3 0 4 2 3 c' → Set.EqOn c' p (Set.Icc 0 2) := by
    simpa only [zero_flux] using
      (constant_field_boundary_value.2.2.2.2 2 3 0 4 2 (by norm_num) (by norm_num)).2
  exact (hu c hc).trans (hu _ affine_solution).symm

private theorem exponential_solution :
    IsSlabSolution 2 3 1 3 (2 * Real.exp 1 + 1) (3 / 2)
      (fun x => 2 * Real.exp (x / 2) + 1) := by
  refine ⟨((contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_id.div_const 2))).add contDiff_const).contDiffOn, ?_, by norm_num, by norm_num⟩
  intro x hx
  have he : HasDerivAt (fun y : ℝ => Real.exp (y / 2)) (Real.exp (x / 2) / 2) x := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_one, one_mul, id_eq] using
      (Real.hasDerivAt_exp (x / 2)).comp x ((hasDerivAt_id x).div_const 2)
  have hd := (he.const_mul 2).add_const 1
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2) x hx)]
  ring

private theorem nonzero_flux :
    (3 / 2 : ℝ) * vtrap 1 * (3 * Real.exp 1 - (2 * Real.exp 1 + 1)) = 3 / 2 := by
  have h := (constant_field_boundary_value.2.2.2.2 2 3 1 3 (2 * Real.exp 1 + 1)
    (by norm_num) (by norm_num)).1 _ (3 / 2) exponential_solution
  exact h.symm

example (c : ℝ → ℝ) (J : ℝ)
    (hc : IsSlabSolution 2 3 1 3 (2 * Real.exp 1 + 1) J c) : J = 3 / 2 := by
  exact ((constant_field_boundary_value.2.2.2.2 2 3 1 3 (2 * Real.exp 1 + 1)
    (by norm_num) (by norm_num)).1 c J hc).trans nonzero_flux

example : ∃ c : ℝ → ℝ, IsSlabSolution 2 3 1 3 (2 * Real.exp 1 + 1) (3 / 2) c ∧
    ∀ c' : ℝ → ℝ, IsSlabSolution 2 3 1 3 (2 * Real.exp 1 + 1) (3 / 2) c' →
      Set.EqOn c' c (Set.Icc 0 2) := by
  simpa only [nonzero_flux] using
    (constant_field_boundary_value.2.2.2.2 2 3 1 3 (2 * Real.exp 1 + 1)
      (by norm_num) (by norm_num)).2

example (c : ℝ → ℝ)
    (hc : IsSlabSolution 2 3 1 3 (2 * Real.exp 1 + 1) (3 / 2) c) :
    Set.EqOn c (fun x => 2 * Real.exp (x / 2) + 1) (Set.Icc 0 2) := by
  obtain ⟨p, _, hu⟩ : ∃ p : ℝ → ℝ, IsSlabSolution 2 3 1 3 (2 * Real.exp 1 + 1) (3 / 2) p ∧
      ∀ c' : ℝ → ℝ, IsSlabSolution 2 3 1 3 (2 * Real.exp 1 + 1) (3 / 2) c' →
        Set.EqOn c' p (Set.Icc 0 2) := by
    simpa only [nonzero_flux] using
      (constant_field_boundary_value.2.2.2.2 2 3 1 3 (2 * Real.exp 1 + 1)
        (by norm_num) (by norm_num)).2
  exact (hu c hc).trans (hu _ exponential_solution).symm

end DomainsTest.Biology.Biochemistry.ConstantField
