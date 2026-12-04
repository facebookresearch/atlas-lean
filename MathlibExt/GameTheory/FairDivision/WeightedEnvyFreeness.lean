/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.Indivisible

/-!
# Weighted envy-freeness for indivisible goods

Weighted envy-freeness with two adjustment parameters is promoted from the Formal-Math repository's
FormalizedPapers formalization of Chakraborty, Segal-Halevi and Suksompong,
*Weighted fairness notions for indivisible items revisited*, Definition 3.1.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- Weighted envy-freeness with parameters `x` and `y`. For each pair of agents `i` and `j`, the
value to `i` of at most one good from `j`'s bundle is credited with factor `y` to `i`'s bundle
and debited with factor `x` from `j`'s bundle before division by the respective weights.
In the fair-division setting the weights are positive and the additive good values are nonnegative. -/
@[expose] public def IsWeightedEnvyFree {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    (w : ι → ℝ) (x y : ℝ) (v : ι → γ → ℝ) (A : γ → ι) : Prop :=
  ∀ i j, ∃ B : Finset γ, B ⊆ bundle A j ∧ B.card ≤ 1 ∧
    (bundleValue v i (bundle A j) - x * bundleValue v i B) / w j ≤
      (bundleValue v i (bundle A i) + y * bundleValue v i B) / w i

/-- Weighted envy-freeness is equivalent to the existence of an adjustment bundle for every
ordered pair of agents. -/
public theorem isWeightedEnvyFree_iff {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {w : ι → ℝ} {x y : ℝ} {v : ι → γ → ℝ} {A : γ → ι} :
    IsWeightedEnvyFree w x y v A ↔
      ∀ i j, ∃ B : Finset γ, B ⊆ bundle A j ∧ B.card ≤ 1 ∧
        (bundleValue v i (bundle A j) - x * bundleValue v i B) / w j ≤
          (bundleValue v i (bundle A i) + y * bundleValue v i B) / w i :=
  Iff.rfl

end MathlibExt.GameTheory.FairDivision.Indivisible
