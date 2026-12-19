/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.TwoDelayGlucoseInsulinSteadyStateWanted

open Filter Topology Set

/-- **Unique positive steady state of the two-delay glucose–insulin model.** Take the constants
and response functions of the two-delay glucose–insulin model of Li and Kuang, with its
conditions (i)–(iv) on `f₁, …, f₅`, each continuous on `[0, ∞)` and continuously differentiable
on `(0, ∞)`. A steady state is a pair `(G, I)` with
`G_in - f₂ G - f₃ G * f₄ I + f₅ I = 0` and `f₁ G - d_i I = 0`; the delays play no role. Let
`H x = G_in - f₂ x - f₃ x * f₄ (f₁ x / d_i) + f₅ (f₁ x / d_i)`. If the increasing limit of `f₃`
at infinity, in `[0, ∞]`, exceeds `(G_in - M₂ + M₅) / m₄`, written as `f₃ X` exceeding it for
some `X ≥ 0`, then the model has a unique steady state with positive glucose and insulin
concentrations, `G*` is the unique root of `H` in `[0, ∞)`, and `I* = f₁ G* / d_i`.

Source: J. Li and Y. Kuang, "Analysis of a Model of the Glucose–Insulin Regulatory System with
Two Delays", SIAM Journal on Applied Mathematics 67(3) (2007), 757–776, Section 3,
Proposition 3.2(i), first part, and Appendix A, (A.1), https://doi.org/10.1137/050634001. -/
public theorem_wanted twoDelayGlucoseInsulin_unique_positive_steadyState
    (f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ)
    (G_in d_i : ℝ)
    (m₁ M₁ M₁' M₂ M₂' k₃ m₄ M₄ M₄' M₅ M₅' : ℝ)
    (hG_in : 0 < G_in) (hd_i : 0 < d_i)
    (hregular : ∀ f ∈ [f₁, f₂, f₃, f₄, f₅], ContinuousOn f (Ici 0) ∧ ContDiffOn ℝ 1 f (Ioi 0))
    (hf₁_pos : ∀ x : ℝ, 0 < x → 0 < f₁ x)
    (hf₁_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₁ x)
    (hf₁_limit : Tendsto f₁ atTop (𝓝 M₁))
    (hM₁' : 0 < M₁')
    (hf₁_deriv_bound : ∀ x : ℝ, 0 < x → |deriv f₁ x| ≤ M₁')
    (hf₁_zero : f₁ 0 = m₁) (hm₁ : 0 < m₁)
    (hf₂_zero : f₂ 0 = 0)
    (hf₂_pos : ∀ x : ℝ, 0 < x → 0 < f₂ x)
    (hf₂_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₂ x)
    (hf₂_limit : Tendsto f₂ atTop (𝓝 M₂))
    (hf₂_deriv_bound : ∀ x : ℝ, 0 < x → deriv f₂ x < M₂')
    (hf₃_zero : f₃ 0 = 0)
    (hf₃_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₃ x)
    (hf₃_pos : ∀ x : ℝ, 0 < x → 0 < f₃ x)
    (hk₃ : 0 < k₃)
    (hf₃_growth : ∀ x : ℝ, 0 < x → f₃ x ≤ k₃ * x)
    (hf₄_zero : f₄ 0 = m₄) (hm₄ : 0 < m₄)
    (hf₄_pos : ∀ x : ℝ, 0 < x → 0 < f₄ x)
    (hf₄_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv f₄ x)
    (hf₄_limit : Tendsto f₄ atTop (𝓝 M₄)) (hM₄ : 0 < M₄)
    (hM₄' : 0 < M₄')
    (hf₄_deriv_bound : ∀ x : ℝ, 0 < x → deriv f₄ x < M₄')
    (hf₅_zero_pos : 0 < f₅ 0)
    (hf₅_pos : ∀ x : ℝ, 0 < x → 0 < f₅ x)
    (hf₅_deriv_neg : ∀ x : ℝ, 0 < x → deriv f₅ x < 0)
    (hf₅_limit : Tendsto f₅ atTop (𝓝 0))
    (hM₅ : 0 < M₅) (hM₅' : 0 < M₅')
    (hf₅_bound : ∀ x : ℝ, 0 < x → f₅ x ≤ M₅)
    (hf₅_deriv_bound : ∀ x : ℝ, 0 < x → |deriv f₅ x| ≤ M₅')
    (hcondition : ∃ X : ℝ, 0 ≤ X ∧ (G_in - M₂ + M₅) / m₄ < f₃ X) :
    ∃ G : ℝ, 0 < G ∧ 0 < f₁ G / d_i ∧
      (∀ x ∈ Ici (0 : ℝ),
        G_in - f₂ x - f₃ x * f₄ (f₁ x / d_i) + f₅ (f₁ x / d_i) = 0 ↔ x = G) ∧
      ∀ GI : ℝ × ℝ,
        (0 < GI.1 ∧ 0 < GI.2 ∧
          G_in - f₂ GI.1 - f₃ GI.1 * f₄ GI.2 + f₅ GI.2 = 0 ∧ f₁ GI.1 - d_i * GI.2 = 0) ↔
        GI = (G, f₁ G / d_i)

end WantedExt.Biology.TwoDelayGlucoseInsulinSteadyStateWanted
