/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BondarevaShapley

@[expose] public section

/-! # Cost-sharing games and their approximate cores

On a finite agent type, a normalized transferable-utility `CoopGame` can be read as a cost
function. An allocation in the `γ`-core collects at least `γ` times the grand coalition's cost and
does not overcharge any coalition, including the grand coalition. Costs, shares and `γ` are
arbitrary reals. At `γ = 1` the two bounds on the total coincide; negating costs and shares then
gives a worth-side core allocation.

Balanced families of weights cover each agent with total weight one. We represent the family on
nonempty coalitions by a function on all coalitions with its empty-coalition weight fixed at zero.
Integral balanced weights additionally take only the values zero and one.

## References

* Kamal Jain and Mohammad Mahdian, "Cost Sharing", in *Algorithmic Game Theory*, Cambridge
  University Press (2007), pp. 385–410, §15.1 and Definitions 15.3, 15.5 and 15.7. Fixing the
  empty weight at zero does not affect the coverage in Definition 15.5 or the objective in (15.2).
-/

namespace MathlibExt.GameTheory.ApproximateCore

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted

variable {Agent : Type*} [Fintype Agent]

/-- **Membership in the `γ`-approximate core.**
Read `c` as a real-valued cost on every coalition of the finite agent type, with `c(∅) = 0` from
`CoopGame`. Real shares `α` are in its `γ`-core if their total is at least `γ * c(A)` and the sum
for each coalition `S` is at most `c(S)`. This includes the grand coalition, so the total is also
at most `c(A)`. These are the inequalities of Jain and Mahdian, "Cost Sharing", Definition 15.7.
Here the costs, shares and `γ` are arbitrary reals. On an empty agent type both bounds are
`0 ≤ 0`. -/
structure IsGammaCore (c : CoopGame Agent) (γ : ℝ) (α : Agent → ℝ) : Prop where
  /-- The total collected meets the approximate budget target. -/
  budgetBalance : γ * c.charFun Set.univ ≤ ∑ j, α j
  /-- Every coalition pays at most its own cost. -/
  noOvercharge : ∀ S : Finset Agent, (∑ j ∈ S, α j) ≤ c.charFun (S : Set Agent)

variable [DecidableEq Agent]

/-- **Balanced coalition weights** (Jain and Mahdian, "Cost Sharing", Definition 15.5).
Each nonempty coalition has nonnegative weight, and the weights of coalitions containing any
fixed agent sum to `1`. The function is extended by `0` at the empty coalition. If there are no
agents the coverage condition is vacuous, leaving just the zero weight at the empty coalition. -/
structure IsBalancedWeights (w : Finset Agent → ℝ) : Prop where
  /-- The empty coalition is not part of the family. -/
  empty : w ∅ = 0
  /-- The weights are nonnegative, including the zero extension. -/
  nonneg : ∀ S, 0 ≤ w S
  /-- The sum of the weights of coalitions containing each agent is one. -/
  coverage : ∀ j : Agent, ∑ S ∈ Finset.univ.filter (fun S => j ∈ S), w S = 1

/-- **A partition gives balanced coalition weights.** On a finite player type, if each player
lies in exactly one coalition of a collection `B` of nonempty coalitions, its indicator gives
balanced weights: coalitions in `B` have weight one and all others have weight zero. The empty
collection has balanced indicator weights when there are no players. -/
theorem isBalancedWeights_indicator {B : Finset (Finset Agent)} (hB : ∅ ∉ B)
    (hcover : ∀ i : Agent, (B.filter (i ∈ ·)).card = 1) :
    IsBalancedWeights (fun S => if S ∈ B then 1 else 0) := by
  refine ⟨by simp [hB], fun S => ?_, fun i => ?_⟩
  · split <;> simp
  · calc
      ∑ S ∈ Finset.univ.filter (i ∈ ·), (if S ∈ B then (1 : ℝ) else 0) =
          ∑ S ∈ (Finset.univ.filter (i ∈ ·)).filter (· ∈ B), (1 : ℝ) :=
        (Finset.sum_filter ..).symm
      _ = ∑ S ∈ B.filter (i ∈ ·), (1 : ℝ) := by
        congr 1
        ext S
        simp [and_comm]
      _ = 1 := by simp [hcover i]

/-- **Integral balanced coalition weights** (Jain and Mahdian, "Cost Sharing", §15.2.2 and
(15.2)). Every nonempty coalition has weight `0` or `1`, and those containing any fixed agent
have total weight `1`. The empty coalition has weight `0`, including when there are no agents. -/
structure IsIntegralBalancedWeights (w : Finset Agent → ℝ) : Prop extends IsBalancedWeights w where
  /-- Each weight is zero or one. -/
  zeroOrOne : ∀ S, w S = 0 ∨ w S = 1

omit [DecidableEq Agent] in
/-- **The `1`-core is the ordinary core.** On a finite agent type, a real allocation `α` is in the
`1`-core of `c` exactly when the negated allocation lies in the worth-side core of the game with
worth `-c(S)` on each coalition. In particular the shares total `c(A)`. This compares Definitions
15.3 and 15.7 of Jain and Mahdian, "Cost Sharing". -/
theorem isGammaCore_one_iff_isCoreAllocation (c : CoopGame Agent) (α : Agent → ℝ) :
    IsGammaCore c 1 α ↔ IsCoreAllocation (-c) (-α) := by
  have hneg (S : Set Agent) : (-c).charFun S = -c.charFun S := rfl
  constructor
  · intro h
    have htotal : c.charFun Set.univ ≤ ∑ j, α j := by
      simpa only [one_mul] using h.budgetBalance
    have hgrand : (∑ j, α j) ≤ c.charFun Set.univ := by
      simpa only [Finset.coe_univ] using h.noOvercharge Finset.univ
    refine ⟨?_, fun S => ?_⟩
    · simpa only [hneg, Pi.neg_apply, Finset.sum_neg_distrib, neg_inj]
        using le_antisymm hgrand htotal
    · simpa only [hneg, Pi.neg_apply, Finset.sum_neg_distrib, neg_le_neg_iff]
        using h.noOvercharge S
  · intro h
    obtain ⟨htotal, hcoalitions⟩ := h
    simp only [hneg, Pi.neg_apply, Finset.sum_neg_distrib, neg_inj] at htotal
    refine ⟨by simpa only [one_mul] using htotal.ge, fun S => ?_⟩
    simpa only [hneg, Pi.neg_apply, Finset.sum_neg_distrib, neg_le_neg_iff] using hcoalitions S

/-- **Game balancedness can be checked on families with zero empty weight.** A worth game on a
finite agent type is balanced exactly when every balanced family on nonempty coalitions has
weighted worth at most the grand coalition's worth. The empty coalition contains no agent and
has worth zero, so setting its weight to zero changes neither condition. -/
theorem isBalanced_iff_forall_isBalancedWeights (v : CoopGame Agent) :
    IsBalanced v ↔ ∀ w : Finset Agent → ℝ, IsBalancedWeights w →
      ∑ S : Finset Agent, w S * v.charFun (S : Set Agent) ≤ v.charFun Set.univ := by
  refine ⟨fun h w hw => h w hw.nonneg hw.coverage, ?_⟩
  intro h w hn hc
  let μ : Finset Agent → ℝ := fun S => if S = ∅ then 0 else w S
  have hμ : IsBalancedWeights μ := by
    refine ⟨by simp [μ], fun S => ?_, fun j => ?_⟩
    · by_cases hS : S = ∅ <;> simp [μ, hS, hn]
    · rw [← hc j]
      apply Finset.sum_congr rfl
      intro S hS
      have hj : j ∈ S := (Finset.mem_filter.mp hS).2
      simp [μ, Finset.ne_empty_of_mem hj]
  calc
    _ = ∑ S : Finset Agent, μ S * v.charFun (S : Set Agent) := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : S = ∅ <;> simp [μ, hS, v.empty]
    _ ≤ _ := h μ hμ

end MathlibExt.GameTheory.ApproximateCore
