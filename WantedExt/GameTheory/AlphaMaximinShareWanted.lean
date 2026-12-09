/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairDivision.Indivisible

/-!
# α-maximin-share allocations
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- **α-maximin-share and maximin-share allocation predicates.** The first
predicate of the returned pair is α-MMS: valuations are nonnegative, `0 < α ≤ 1`,
and every agent receives value at least α times its maximin share. The second
predicate is MMS, the specialization of the first at `α = 1`.

Agents and goods are finite. The agent type is nonempty so that the minimum over
one bundle per agent is defined. The imported `bundleValue` sums individual good
values, and `maximinShare` maximizes the minimum bundle value over all partitions.
A total function `A : γ → ι` assigns every good to exactly one agent; empty
bundles and an empty goods type are permitted. The predicates are false outside
the domain of nonnegative valuations and, for α-MMS, outside `(0, 1]`.

Source: D. Kurokawa, A. D. Procaccia and J. Wang, *Fair Enough: Guaranteeing
Approximate Maximin Shares*, Journal of the ACM 65(2) (2018); EC 2016. -/
def_wanted alphaMMSPredicates {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] [DecidableEq ι] [Nonempty ι] (v : ι → γ → ℝ) :
    { P : (ℝ → (γ → ι) → Prop) × ((γ → ι) → Prop) //
      (∀ (α : ℝ) (A : γ → ι), P.1 α A ↔
        (∀ i g, 0 ≤ v i g) ∧ (0 < α ∧ α ≤ 1) ∧
          ∀ i, α * maximinShare v i ≤ value v A i) ∧
      (∀ (A : γ → ι), P.2 A ↔ P.1 1 A) }

end MathlibExt.GameTheory.FairDivision.Indivisible
