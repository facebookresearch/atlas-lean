/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.HodgkinHuxley
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace WantedExt.Biology.ConstantFieldWanted

open MathlibExt.Biology.Biophysics.HodgkinHuxley (vtrap)

/-- `IsSlabSolution a D w c₀ cₐ J c` holds when `c : ℝ → ℝ` is continuously differentiable
on `[0, a]`, satisfies `c'(x) - (w / a) c(x) = -J / D` at every `x ∈ [0, a]`, where `c'`
is the derivative of `c` within `[0, a]`, and has `c 0 = c₀` and `c a = cₐ`. -/
def IsSlabSolution (a D w c₀ cₐ J : ℝ) (c : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 c (Set.Icc 0 a) ∧
    (∀ x ∈ Set.Icc 0 a,
      derivWithin c (Set.Icc 0 a) x - (w / a) * c x = -J / D) ∧
    c 0 = c₀ ∧ c a = cₐ

/-- The Bernoulli factor `ψ(w) = w / (exp(w) - 1)` for `w ≠ 0`, `ψ(0) = 1`, is continuous
and strictly positive, and for all real `w, c₀, cₐ` it satisfies `ψ(-w) = exp(w) ψ(w)` and
`-ψ(-w) (c₀ exp(-w) - cₐ) = ψ(w) (cₐ exp(w) - c₀)`. Here `ψ` is the existing function
`MathlibExt.Biology.Biophysics.HodgkinHuxley.vtrap`. For positive slab width `a` and diffusion
coefficient `D`, every `C¹` solution of `c' - (w/a)c = -J/D` with endpoints `c₀, cₐ` has flux
`J = (D/a) ψ(w) (c₀ exp(w) - cₐ)`, and this flux admits a solution unique on `[0, a]`.
The field `w` and both endpoint values are arbitrary reals, including zero field. Profiles
are represented by real functions; endpoint derivatives are within `[0, a]`, and uniqueness
asserts equality only on that slab.

Source: generalising O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field
equation' in membrane ion transport", Journal of General Physiology 149(10) (2017), 911–920,
https://doi.org/10.1085/jgp.201711839, Appendix A, equations (A2)–(A8), which derive the flux
formula for nonzero reduced voltage, and "The Goldman current equation", equations
(13a)–(14), which combine the cation and anion currents. -/
public theorem_wanted constant_field_boundary_value :
    Continuous vtrap ∧
    (∀ w : ℝ, 0 < vtrap w) ∧
    (∀ w : ℝ, vtrap (-w) = Real.exp w * vtrap w) ∧
    (∀ w c₀ cₐ : ℝ,
      -vtrap (-w) * (c₀ * Real.exp (-w) - cₐ) =
        vtrap w * (cₐ * Real.exp w - c₀)) ∧
    (∀ a D w c₀ cₐ : ℝ, 0 < a → 0 < D →
      (∀ (c : ℝ → ℝ) (J : ℝ), IsSlabSolution a D w c₀ cₐ J c →
        J = (D / a) * vtrap w * (c₀ * Real.exp w - cₐ)) ∧
      (∃ c : ℝ → ℝ,
        IsSlabSolution a D w c₀ cₐ
          ((D / a) * vtrap w * (c₀ * Real.exp w - cₐ)) c ∧
        ∀ c' : ℝ → ℝ,
          IsSlabSolution a D w c₀ cₐ
            ((D / a) * vtrap w * (c₀ * Real.exp w - cₐ)) c' →
          Set.EqOn c' c (Set.Icc 0 a)))

end WantedExt.Biology.ConstantFieldWanted
