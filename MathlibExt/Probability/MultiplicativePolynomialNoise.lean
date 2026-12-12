/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.Calculus.MvPolynomial

/-!
# First-order Gaussian errors in polynomial observations

The noise multiplier is shared by all observations evaluated on a given vector. The following
law is for one polynomial; it makes no independence claim about distinct observations.
-/

@[expose] public section

namespace MvPolynomial

open MeasureTheory ProbabilityTheory WithLp

/-- For any polynomial `p` in finitely many real coordinates, base point `x` and direction `z`,
the derivative at zero of `ε ↦ p((1 + εz) ⊙ x)` is `∑ᵢ (∂ᵢp)(x) xᵢ zᵢ`. This is the coefficient
of the noise amplitude, not an equality between the finite perturbation and its linearization.

Sources:
* Harrington, Ho and Meshkat, *A Parameter-Free Model Comparison Test Using Differential Algebra*,
  arXiv:1603.09730, §4.1, Taylor expansion preceding (4.1). -/
theorem hasDerivAt_eval_multiplicative_noise {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (x z : ι → ℝ) :
    HasDerivAt (fun ε : ℝ => eval (fun i => (1 + ε * z i) * x i) p)
      (∑ i, eval x (pderiv i p) * x i * z i) 0 := by
  let u (ε : ℝ) (i : ι) := (1 + ε * z i) * x i
  have hu : HasDerivAt u (fun i => z i * x i) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [u] using ((((hasDerivAt_id (0 : ℝ)).mul_const (z i)).const_add 1).mul_const (x i))
  have hu0 : u 0 = x := by funext i; simp [u]
  have h := p.hasDerivWithinAt_eval (s := Set.univ) hu.hasDerivWithinAt
  simpa [hu0, mul_assoc, mul_left_comm, mul_comm, u] using h

/-- For a fixed polynomial `p` in finitely many real coordinates and fixed base observation `x`,
let `Z` be a standard Euclidean Gaussian (independent standard normal coordinates). The slope
at `ε = 0` of `p((1 + εZ) ⊙ x)` is a centered Gaussian with variance `‖∇p(x) ⊙ x‖₂²`, including
the degenerate law when the variance is zero. This describes a single observation error.

Sources:
* Harrington, Ho and Meshkat, *A Parameter-Free Model Comparison Test Using Differential Algebra*,
  arXiv:1603.09730, §4.1, (4.1) and the first-order entrywise scale following it. -/
theorem map_deriv_eval_multiplicative_noise {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    let w : EuclideanSpace ℝ ι := toLp 2 fun i => eval x (pderiv i p) * x i
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z =>
      deriv (fun ε : ℝ => eval (fun i => (1 + ε * z i) * x i) p) 0) =
      gaussianReal 0 (‖w‖ ^ 2).toNNReal := by
  intro w
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) w
  have he : (fun z : EuclideanSpace ℝ ι =>
      deriv (fun ε : ℝ => eval (fun i => (1 + ε * z i) * x i) p) 0) = L := by
    funext z
    rw [(hasDerivAt_eval_multiplicative_noise p x z).deriv]
    change _ = inner ℝ w z
    simp [PiLp.inner_apply, w, mul_comm, mul_left_comm, mul_assoc]
  rw [he, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  simp [L]

end MvPolynomial
