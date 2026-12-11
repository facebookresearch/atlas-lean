/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CoefficientIntegrals
import Mathlib.Tactic.NormNum

/-!
# Tests for coefficient integrals on algebraic branches

The examples use the simple root `1` of quadratic polynomials in one and two
base coordinates. They derive the branch equation and the coefficient formula
for positive first-order indices.

## Main results

* `MathlibExtTest.Combinatorics.CoefficientIntegrals.one_coordinate`
* `MathlibExtTest.Combinatorics.CoefficientIntegrals.two_coordinates`
-/

public section

open scoped BigOperators

namespace MathlibExtTest.Combinatorics.CoefficientIntegrals

open MathlibExt.Combinatorics.CoefficientIntegralsWanted

noncomputable section

private def quadratic (d : ℕ) : MvPolynomial (Option (Fin d)) ℂ :=
  MvPolynomial.X none ^ 2 - (1 + ∑ j : Fin d, MvPolynomial.X (some j))

private theorem quadratic_branch (d : ℕ) (hd : 1 ≤ d) :
    ∃ (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ),
      IsOpen U ∧ (0 : Fin d → ℂ) ∈ U ∧ AnalyticOnNhd ℂ f U ∧ f 0 = 1 ∧
      (∀ z ∈ U, f z ^ 2 = 1 + ∑ j, z j) ∧
      ∀ (r : Fin d → ℝ) (_hr : ∀ j, 0 < r j)
        (_hpolydisk : ∀ z : Fin d → ℂ, (∀ j, ‖z j‖ ≤ r j) → z ∈ U),
        TorusIntegrable (fun z => f z * ∏ j, (z j) ^ (-2 : ℤ)) 0 r ∧
        branchCoefficient d f (fun _ => 1) = ((2 * Real.pi * Complex.I) ^ d)⁻¹ *
          torusIntegral (fun z => f z * ∏ j, (z j) ^ (-2 : ℤ)) 0 r := by
  have hroot : MvPolynomial.eval (fun i => i.elim (1 : ℂ) (0 : Fin d → ℂ))
      (quadratic d) = 0 := by simp [quadratic]
  have hsimple : MvPolynomial.eval (fun i => i.elim (1 : ℂ) (0 : Fin d → ℂ))
      (MvPolynomial.pderiv none (quadratic d)) ≠ 0 := by
    norm_num [quadratic, MvPolynomial.pderiv_pow]
  obtain ⟨U, V, f, hU, hU0, hV, hV0, hf, hf0, e, he, hei, hint⟩ :=
    coefficient_integrals_on_local_algebraic_branch d hd (quadratic d) 1 hroot hsimple
  refine ⟨U, f, hU, hU0, hf, hf0, ?_, ?_⟩
  · intro z hz
    have hzero := (e.symm ⟨z, hz⟩).property.2
    have hgraph := hei ⟨z, hz⟩
    have hzero' : f z ^ 2 - (1 + ∑ j, z j) = 0 := by
      change MvPolynomial.eval (fun i => i.elim
        (e.symm ⟨z, hz⟩ : (Fin d → ℂ) × ℂ).2
        (e.symm ⟨z, hz⟩ : (Fin d → ℂ) × ℂ).1) (quadratic d) = 0 at hzero
      rw [hgraph] at hzero
      simpa [quadratic] using hzero
    exact sub_eq_zero.mp hzero'
  · intro r hr hpolydisk
    simpa using hint r hr hpolydisk (fun _ => 1)

/-- `MathlibExtTest.Combinatorics.CoefficientIntegrals.one_coordinate` checks
an analytic branch of the quadratic equation and its first coefficient integral. -/
public theorem one_coordinate :
    ∃ (U : Set (Fin 1 → ℂ)) (f : (Fin 1 → ℂ) → ℂ),
      IsOpen U ∧ (0 : Fin 1 → ℂ) ∈ U ∧ AnalyticOnNhd ℂ f U ∧ f 0 = 1 ∧
      (∀ z ∈ U, f z ^ 2 = 1 + z 0) ∧
      ∀ (r : Fin 1 → ℝ) (_hr : ∀ j, 0 < r j)
        (_hpolydisk : ∀ z : Fin 1 → ℂ, (∀ j, ‖z j‖ ≤ r j) → z ∈ U),
        TorusIntegrable (fun z => f z * (z 0) ^ (-2 : ℤ)) 0 r ∧
        branchCoefficient 1 f (fun _ => 1) = (2 * Real.pi * Complex.I)⁻¹ *
          torusIntegral (fun z => f z * (z 0) ^ (-2 : ℤ)) 0 r := by
  simpa only [Fin.sum_univ_one, Fin.prod_univ_one, pow_one] using
    quadratic_branch 1 (by decide)

/-- `MathlibExtTest.Combinatorics.CoefficientIntegrals.two_coordinates` checks
an analytic branch with two base coordinates and its mixed coefficient integral. -/
public theorem two_coordinates :
    ∃ (U : Set (Fin 2 → ℂ)) (f : (Fin 2 → ℂ) → ℂ),
      IsOpen U ∧ (0 : Fin 2 → ℂ) ∈ U ∧ AnalyticOnNhd ℂ f U ∧ f 0 = 1 ∧
      (∀ z ∈ U, f z ^ 2 = 1 + (z 0 + z 1)) ∧
      ∀ (r : Fin 2 → ℝ) (_hr : ∀ j, 0 < r j)
        (_hpolydisk : ∀ z : Fin 2 → ℂ, (∀ j, ‖z j‖ ≤ r j) → z ∈ U),
        TorusIntegrable (fun z => f z * ∏ j, (z j) ^ (-2 : ℤ)) 0 r ∧
        branchCoefficient 2 f (fun _ => 1) = ((2 * Real.pi * Complex.I) ^ 2)⁻¹ *
          torusIntegral (fun z => f z * ∏ j, (z j) ^ (-2 : ℤ)) 0 r := by
  simpa only [Fin.sum_univ_two] using quadratic_branch 2 (by decide)

end

end MathlibExtTest.Combinatorics.CoefficientIntegrals
