/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairDivision.Indivisible
public import MathlibExt.GameTheory.WeightedEnvyFreeness

/-!
# Weighted envy-freeness up to one good

A weighted envy predicate. `IsWEF1` is defined, and
`isWEF1_iff_isEF1_of_equal_entitlements` is proved, in
`MathlibExt.GameTheory.WeightedEnvyFreeness`.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- **Weighted envy-freeness.**
Weighted envy-freeness for additive valuations: entitlements are strictly positive,
and each agent values its own bundle per unit entitlement at least as much as any other
agent's bundle per unit entitlement. -/
def IsWEF {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (w : ι → ℝ) (A : γ → ι) : Prop :=
  (∀ i, 0 < w i) ∧
    ∀ i j, bundleValue v i (bundle A j) / w j ≤ value v A i / w i

end MathlibExt.GameTheory.FairDivision.Indivisible
