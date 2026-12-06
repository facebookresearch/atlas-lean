/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairDivision.Indivisible

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.MixedGoodsChoresWanted

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- An item is a good for an agent when that agent values it positively. -/
def IsGood {ι γ : Type*} (v : ι → γ → ℝ) (i : ι) (o : γ) : Prop :=
  0 < v i o

/-- An item is a chore for an agent when that agent values it negatively. -/
def IsChore {ι γ : Type*} (v : ι → γ → ℝ) (i : ι) (o : γ) : Prop :=
  v i o < 0

/-- **Mixed EF1 and PROP1.** Specify the two fairness predicates for a complete allocation
`A : γ → ι` of finitely many items among finitely many agents, with arbitrary-sign additive
real utilities given by `bundleValue`. Goods and chores are classified separately for each agent.

The first predicate eliminates envy by erasing one item from both bundles, whenever their union
is nonempty. It extends the goods-only notion `IsEF1` to mixed utilities. The second predicate
requires each agent to reach its proportional share already, by adding one good it does not
own, or by removing one chore it owns. The share is the quotient corresponding to
`IsProportional`; nonempty agents are assumed so that the agent cardinality is positive.

Sources: H. Aziz, I. Caragiannis, A. Igarashi and T. Walsh, "Fair allocation of indivisible
goods and chores", IJCAI 2019; Autonomous Agents and Multi-Agent Systems 36 (2022).
H. Aziz, H. Moulin and F. Sandomirskiy, "A polynomial-time algorithm for computing a Pareto
optimal and almost proportional allocation", Operations Research Letters 48(5) (2020),
arXiv:1909.00740. -/
def_wanted mixedFairDivisionNotions {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] [DecidableEq γ] [Nonempty ι] (v : ι → γ → ℝ) (A : γ → ι) :
    { fairness : Prop × Prop //
      (fairness.1 ↔ ∀ i j : ι, (bundle A i ∪ bundle A j).Nonempty →
        ∃ o ∈ bundle A i ∪ bundle A j,
          bundleValue v i ((bundle A j).erase o) ≤
            bundleValue v i ((bundle A i).erase o)) ∧
      (fairness.2 ↔ ∀ i : ι,
        let share := bundleValue v i Finset.univ / (Fintype.card ι : ℝ)
        share ≤ value v A i ∨
          (∃ o : γ, o ∉ bundle A i ∧ IsGood v i o ∧
            share ≤ bundleValue v i (insert o (bundle A i))) ∨
          (∃ o : γ, o ∈ bundle A i ∧ IsChore v i o ∧
            share ≤ bundleValue v i ((bundle A i).erase o))) }

end MathlibExt.GameTheory.FairDivision.MixedGoodsChoresWanted

end
