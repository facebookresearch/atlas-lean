/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open Set MeasureTheory
open scoped BigOperators

namespace WantedExt.Biology

/-- Adjoint gradient of the time-integrated dengue reproduction number. The first state index
labels eggs, larvae, pupae, and adult female mosquitoes, in that order; each stage has `J`
sequential substates. The adult population is the sum of all adult substates.
`p : Fin m → ℝ` contains all intervention times; mortality and capacity profiles are encoded
in the residual `h`. All reproduction-number factors other than `N_H` may depend on time,
including through temperature. `N_H` is the human population, `n_B` the bites per gonotrophic
cycle, `gammaAE` the reciprocal cycle length, `gammaAD` adult mortality, `etaH` and `gammaV`
reciprocal intrinsic and extrinsic incubation periods, and `phiHV`, `phiVH` per-bite
transmission probabilities.

For a solution family with parameter-independent initial state satisfying `g`, let `K` be the
velocity Jacobian of `h` along the forward trajectory at `p`. A row-linear-map adjoint satisfies
`lambda' ∘ K = lambda ∘ (partial_x h - K') + partial_x R0`, with `lambda T = 0`.
Then the Fréchet derivative of the scheduling objective is the integral of
`lambda ∘ partial_p h`. Thus the same forward trajectory and backward adjoint determine every
intervention-time derivative.

This states the classical smooth-sensitivity form: continuity of the objective and its state
derivative, continuous parameter sensitivities of state and velocity, the mixed-derivative
identity, and time differentiability of `K` and the adjoint make differentiation under the
integral and integration by parts explicit. The gradient integrand is assumed integrable.

Source: A. Vajdi, L. W. Cohnstaedt, C. M. Scoglio and H. Shakeri,
"Optimal scheduling of dengue vector control", arXiv (2026), Section 2 and Appendix,
Theorem A.1, https://doi.org/10.48550/arXiv.2605.12441; published in
Journal of Theoretical Biology 637 (2027), 112617,
https://doi.org/10.1016/j.jtbi.2026.112617. -/
public theorem_wanted dengue_adjoint_gradient
    (m J : ℕ) (T : ℝ) (hT : 0 ≤ T) (p : Fin m → ℝ)
    (U : Set (Fin m → ℝ)) (hU : IsOpen U) (hp : p ∈ U)
    (N_H : ℝ) (n_B etaH phiHV phiVH gammaAE gammaAD gammaV : ℝ → ℝ)
    (R0 : ((Fin 4 × Fin J) → ℝ) → ℝ → ℝ)
    (hR0Formula : ∀ y t, R0 y t =
      (∑ j : Fin J, y (3, j)) / N_H * n_B t ^ 2 * gammaAE t ^ 2 * phiHV t * phiVH t *
        (gammaAD t)⁻¹ * (etaH t)⁻¹ * (1 + gammaAD t / gammaV t)⁻¹)
    (hR0Smooth : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun y => R0 y t))
    (hR0Continuous : ContinuousOn (fun z : ((Fin 4 × Fin J) → ℝ) × ℝ => R0 z.1 z.2)
      (univ ×ˢ Icc 0 T))
    (hR0GradientContinuous : ContinuousOn
      (fun z : ((Fin 4 × Fin J) → ℝ) × ℝ => fderiv ℝ (fun y => R0 y z.2) z.1)
      (univ ×ˢ Icc 0 T))
    (h : ((Fin 4 × Fin J) → ℝ) → ((Fin 4 × Fin J) → ℝ) → (Fin m → ℝ) → ℝ →
      ((Fin 4 × Fin J) → ℝ))
    (hh : ∀ t ∈ Icc 0 T, ContDiff ℝ 1
      (fun z : ((Fin 4 × Fin J) → ℝ) × ((Fin 4 × Fin J) → ℝ) × (Fin m → ℝ) =>
        h z.1 z.2.1 z.2.2 t))
    (x v : (Fin m → ℝ) → ℝ → ((Fin 4 × Fin J) → ℝ))
    (hxContinuous : ContinuousOn (fun z : (Fin m → ℝ) × ℝ => x z.1 z.2)
      (U ×ˢ Icc 0 T))
    (hxDifferentiable : ∀ q ∈ U, ∀ t ∈ Icc 0 T,
      DifferentiableAt ℝ (fun r => x r t) q)
    (hxSensitivityContinuous : ContinuousOn
      (fun z : (Fin m → ℝ) × ℝ => fderiv ℝ (fun q => x q z.2) z.1)
      (U ×ˢ Icc 0 T))
    (hvDifferentiable : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (fun q => v q t) p)
    (hvSensitivityContinuous : ContinuousOn
      (fun t => fderiv ℝ (fun q => v q t) p) (Icc 0 T))
    (hvelocity : ∀ q ∈ U, ∀ t ∈ Icc 0 T, HasDerivAt (x q) (v q t) t)
    (hmixed : ∀ dp : Fin m → ℝ, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => fderiv ℝ (fun q => x q s) p dp)
        (fderiv ℝ (fun q => v q t) p dp) t)
    (hforward : ∀ q ∈ U, ∀ t ∈ Icc 0 T, h (x q t) (v q t) q t = 0)
    (x0 : (Fin 4 × Fin J) → ℝ)
    (g : ((Fin 4 × Fin J) → ℝ) → ((Fin 4 × Fin J) → ℝ))
    (hinitial : ∀ q ∈ U, x q 0 = x0) (hg : g x0 = 0)
    (K : ℝ → ((Fin 4 × Fin J) → ℝ) →L[ℝ] ((Fin 4 × Fin J) → ℝ))
    (hK : ∀ t ∈ Icc 0 T,
      K t = fderiv ℝ (fun w => h (x p t) w p t) (v p t))
    (hKContinuous : ContinuousOn K (Icc 0 T))
    (hKDerivative : ∀ t ∈ Ioo 0 T, HasDerivAt K (deriv K t) t)
    (hKDerivativeContinuous : ContinuousOn (deriv K) (Icc 0 T))
    (lambda : ℝ → ((Fin 4 × Fin J) → ℝ) →L[ℝ] ℝ)
    (hlambdaContinuous : ContinuousOn lambda (Icc 0 T))
    (hlambdaDerivative : ∀ t ∈ Ioo 0 T, HasDerivAt lambda (deriv lambda t) t)
    (hlambdaDerivativeContinuous : ContinuousOn (deriv lambda) (Icc 0 T))
    (hadjoint : ∀ t ∈ Ioo 0 T,
      (deriv lambda t).comp (K t) =
        (lambda t).comp (fderiv ℝ (fun y => h y (v p t) p t) (x p t) - deriv K t) +
          fderiv ℝ (fun y => R0 y t) (x p t))
    (hterminal : lambda T = 0)
    (hgradientIntegrable : IntervalIntegrable
      (fun t => (lambda t).comp (fderiv ℝ (fun q => h (x p t) (v p t) q t) p))
      volume 0 T) :
    HasFDerivAt (fun q => ∫ t in 0..T, R0 (x q t) t)
      (∫ t in 0..T, (lambda t).comp
        (fderiv ℝ (fun q => h (x p t) (v p t) q t) p)) p

end WantedExt.Biology
