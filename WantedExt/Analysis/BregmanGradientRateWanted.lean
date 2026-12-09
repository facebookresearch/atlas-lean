/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.FirstOrderCondition
public import MathlibExt.Analysis.Convex.MirrorDescent
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

open Finset
open MathlibExt.Analysis.Convex.MirrorDescent

namespace WantedExt.Analysis.BregmanGradientRateWanted

/-- **Rate of the Bregman gradient method under relative smoothness.** Let `X ⊆ ℝⁿ` be a
nonempty compact convex set with relative interior `X^o`, let `ω : ℝⁿ → ℝ` be convex on `X`
and differentiable at every point of `X`, and write `V_y(x)` for its Bregman divergence
`bregman ω (fderiv ℝ ω) y x`. Let `f : ℝⁿ → ℝ` be convex on `X` and differentiable at every
point of `X`, and let `γ > 0` satisfy condition (8),
`f x ≤ f y + Df(y)(x - y) + γ V_y(x)` for all `x ∈ X` and `y ∈ X^o`. Let
`x_0, x_1, … ∈ X^o` be iterates of the Bregman gradient method, each `x_{t+1}` minimizing
`x ↦ f(x_t) + Df(x_t)(x - x_t) + γ V_{x_t}(x)` over `X`, and let `x⋆` minimize `f` over `X`.
Then `f(x_{t+1}) ≤ f(x_t)` for every `t`, and for every `N ≥ 1`,
`∑_{t=1}^N (f(x_t) - f(x⋆)) ≤ γ V_{x_0}(x⋆)` and hence
`f(x_N) - f(x⋆) ≤ γ V_{x_0}(x⋆) / N`.

Source: B. Birnbaum, N. R. Devanur and L. Xiao, *Distributed algorithms via gradient descent
for Fisher markets*, in Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11),
Theorem 3 (Sections 2.2 and 3), https://doi.org/10.1145/1993574.1993594. -/
public theorem_wanted bregman_gradient_rate
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {ω f : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ} (hγ : 0 < γ)
    (hXne : X.Nonempty) (hXc : IsCompact X) (hXconv : Convex ℝ X)
    (hωconv : ConvexOn ℝ X ω) (hωdiff : ∀ y ∈ X, DifferentiableAt ℝ ω y)
    (hfconv : ConvexOn ℝ X f) (hfdiff : ∀ y ∈ X, DifferentiableAt ℝ f y)
    (hrel : ∀ x ∈ X, ∀ y ∈ intrinsicInterior ℝ X,
      f x ≤ f y + (fderiv ℝ f y) (x - y) + γ * bregman ω (fderiv ℝ ω) y x)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : ∀ t, x t ∈ intrinsicInterior ℝ X)
    (hstep : ∀ t, IsMinOn
      (fun u => f (x t) + (fderiv ℝ f (x t)) (u - x t) +
        γ * bregman ω (fderiv ℝ ω) (x t) u) X (x (t + 1)))
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : xstar ∈ X)
    (hmin : IsMinOn f X xstar) :
    (∀ t, f (x (t + 1)) ≤ f (x t)) ∧
    (∀ N : ℕ, 1 ≤ N →
      (∑ t ∈ range N, (f (x (t + 1)) - f xstar)) ≤
        γ * bregman ω (fderiv ℝ ω) (x 0) xstar) ∧
    (∀ N : ℕ, 1 ≤ N →
      f (x N) - f xstar ≤ γ * bregman ω (fderiv ℝ ω) (x 0) xstar / (N : ℝ))

end WantedExt.Analysis.BregmanGradientRateWanted
