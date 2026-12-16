/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Chemistry.ContractedGaussianBasisFunction

/-! # Regression checks for spherical Gaussian-type orbitals -/

namespace MathlibExtTest.Chemistry.ContractedGaussianBasisFunction

open MathlibExt.Chemistry.ContractedGaussianBasisFunctionWanted

noncomputable section

/-- The harmonic homogeneous quadratic `x₀ * x₁` used as the angular factor. -/
private def testPoly : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3)

/-- `testPoly` is homogeneous of degree two. -/
private theorem testPoly_homogeneous : testPoly.IsHomogeneous 2 :=
  (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).mul
    (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3))

/-- `testPoly` has vanishing polynomial Laplacian. -/
private theorem testPoly_harmonic :
    (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i testPoly)) = 0 := by
  have h : ∀ i : Fin 3,
      MvPolynomial.pderiv i (MvPolynomial.pderiv i testPoly) = 0 := by
    intro i
    fin_cases i <;> simp [testPoly]
  simp only [h, Finset.sum_const_zero]

/-- A nonzero centre on the `x₂`-axis. -/
private def testCenter : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- A displacement with nonzero `x₀`- and `x₁`-coordinates, where `testPoly` is nonzero. -/
private def testDisp : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

/-- The orbital with `ζ = 1`, `N = 2`, `j = 1` at `testCenter` is a Schwartz function. -/
private theorem orbital_schwartz :
    ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℝ,
      (f : EuclideanSpace ℝ (Fin 3) → ℝ) = fun r =>
        2 * ‖r - testCenter‖ ^ (2 * 1) *
          MvPolynomial.eval (fun i => (r - testCenter) i) testPoly *
          Real.exp (-1 * ‖r - testCenter‖ ^ 2) :=
  sphericalGaussian_schwartz testCenter 1 one_pos 2 1 2 testPoly testPoly_homogeneous
    testPoly_harmonic

/-- The concrete orbital is continuous, as it agrees with a Schwartz function. -/
private theorem orbital_continuous : Continuous (fun r : EuclideanSpace ℝ (Fin 3) =>
    2 * ‖r - testCenter‖ ^ (2 * 1) *
      MvPolynomial.eval (fun i => (r - testCenter) i) testPoly *
      Real.exp (-1 * ‖r - testCenter‖ ^ 2)) := by
  obtain ⟨f, hf⟩ := orbital_schwartz
  simpa only [← hf] using f.continuous

/-- At its centre the orbital vanishes, since the radial factor does (`j = 1`). -/
private theorem orbital_at_center (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℝ)
    (hf : (f : EuclideanSpace ℝ (Fin 3) → ℝ) = fun r =>
      2 * ‖r - testCenter‖ ^ (2 * 1) *
        MvPolynomial.eval (fun i => (r - testCenter) i) testPoly *
        Real.exp (-1 * ‖r - testCenter‖ ^ 2)) :
    f testCenter = 0 := by
  simp only [hf, sub_self, norm_zero, zero_pow (by decide : 2 * 1 ≠ 0), mul_zero,
    zero_mul]

/-- Off centre the orbital takes the nonzero value `4 * exp (-2)`. -/
private theorem orbital_off_center (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℝ)
    (hf : (f : EuclideanSpace ℝ (Fin 3) → ℝ) = fun r =>
      2 * ‖r - testCenter‖ ^ (2 * 1) *
        MvPolynomial.eval (fun i => (r - testCenter) i) testPoly *
        Real.exp (-1 * ‖r - testCenter‖ ^ 2)) :
    f (testCenter + testDisp) = 4 * Real.exp (-2) := by
  have hnorm : ‖testDisp‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [testDisp]
  have heval : MvPolynomial.eval (fun i ↦ testDisp i) testPoly = 1 := by
    simp [testPoly, testDisp, map_mul, MvPolynomial.eval_X]
  have hsub : testCenter + testDisp - testCenter = testDisp := by simp
  simp only [hf, hsub, mul_one, hnorm, heval]
  norm_num

end

end MathlibExtTest.Chemistry.ContractedGaussianBasisFunction
