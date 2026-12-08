/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A causal susceptibility on the upper half-plane -/

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Physics

/-- A real causal kernel in `L¹(ℝ) ∩ L²(ℝ)` has susceptibility
`F(ω) = ∫₀^∞ χ(t) exp(iωt) dt`, holomorphic on the open upper half-plane and continuous,
uniformly continuous and bounded by `‖χ‖₁` on its closure. Its Hardy `H²` condition is expressed
by square-integrable horizontal lines with a common finite bound. Its boundary squared norm
is exactly `2π ∫ℝ |χ(t)|² dt`. The susceptibility vanishes uniformly at infinity throughout
the closed upper half-plane and satisfies `F(-conj ω) = conj (F ω)` there; on the real axis,
its real part is even and its imaginary part is odd. All integrals use Lebesgue measure.

Sources: E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, 2nd ed., Oxford
University Press, 1948, Theorem 95, pp. 128–131; J. D. Jackson, *Classical Electrodynamics*,
3rd ed., Wiley, 1999, Section 7.10, Eqs. (7.108)–(7.115), pp. 330–333; H. M. Nussenzveig,
*Causality and Dispersion Relations*, Academic Press, 1972, Chapter 1. -/
public theorem_wanted causalSusceptibility_upperHalfPlane (χ : ℝ → ℝ)
    (hcausal : ∀ t : ℝ, t < 0 → χ t = 0)
    (hL1 : MemLp χ 1 volume) (hL2 : MemLp χ 2 volume) :
    let F : ℂ → ℂ := fun ω =>
      ∫ t : ℝ in Set.Ioi 0, (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))
    let E : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ t : ℝ, ENNReal.ofReal (χ t ^ 2)
    DifferentiableOn ℂ F {ω : ℂ | 0 < ω.im} ∧
    ContinuousOn F {ω : ℂ | 0 ≤ ω.im} ∧
    UniformContinuousOn F {ω : ℂ | 0 ≤ ω.im} ∧
    (∀ ω : ℂ, 0 ≤ ω.im → ‖F ω‖ ≤ (eLpNorm χ 1 volume).toReal) ∧
    (∀ y : ℝ, 0 < y →
      MemLp (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) 2 volume ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)) ≤ E) ∧
    (∫⁻ x : ℝ, ENNReal.ofReal (‖F (x : ℂ)‖ ^ 2)) = E ∧
    E < ⊤ ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ ω : ℂ, 0 ≤ ω.im → R ≤ ‖ω‖ → ‖F ω‖ < ε) ∧
    (∀ ω : ℂ, 0 ≤ ω.im → F (-star ω) = star (F ω)) ∧
    (∀ x : ℝ, (F ((-x : ℝ) : ℂ)).re = (F (x : ℂ)).re) ∧
    (∀ x : ℝ, (F ((-x : ℝ) : ℂ)).im = -(F (x : ℂ)).im)

end WantedExt.Physics
