/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace WantedExt.Economics.AffineOrderEquivalenceWanted

/-- **An affine functional that weakly respects another's order is a nonnegative affine
transform of it.** Let `X` be a nonempty convex subset of a real vector space, and let
`u₁ u₂ : X → ℝ` satisfy the affinity equation
`uₖ (t • x + (1 - t) • y) = t * uₖ x + (1 - t) * uₖ y` for `x y ∈ X` and `t ∈ [0, 1]`.
Then there are `α ≥ 0` and `β ∈ ℝ` with `u₂ = α * u₁ + β` on `X` if and only if
`u₁ x ≥ u₁ y` implies `u₂ x ≥ u₂ y` for all `x y ∈ X`.

The maps are stated as `E → ℝ` functions with all conditions restricted to `X`,
where `E` is the ambient real vector space.

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
Econometrica 76(2) (2008), 263–305, https://doi.org/10.1111/j.1468-0262.2008.00834.x,
Appendix C.1, Lemma 14 (p. 295). The source cites Ghirardato, Maccheroni and
Marinacci (2004), Corollary B.3, for the proof. -/
public theorem_wanted affineOrderEquivalence
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (hs : Convex ℝ s) (hne : s.Nonempty)
    (u₁ u₂ : E → ℝ)
    (h₁ : ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      u₁ (t • x + (1 - t) • y) = t * u₁ x + (1 - t) * u₁ y)
    (h₂ : ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      u₂ (t • x + (1 - t) • y) = t * u₂ x + (1 - t) * u₂ y) :
    (∃ α β : ℝ, 0 ≤ α ∧ ∀ x ∈ s, u₂ x = α * u₁ x + β) ↔
      ∀ x ∈ s, ∀ y ∈ s, u₁ y ≤ u₁ x → u₂ y ≤ u₂ x

end WantedExt.Economics.AffineOrderEquivalenceWanted
