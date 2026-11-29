/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.AffineCongestionGame
import Mathlib.Data.Fintype.BigOperators

/-! # Computing costs in fair cost-sharing games

With finitely many players and resources, the player shares of each used resource
sum to its full cost; unused resources contribute nothing. For two parallel links
of nonnegative costs, a player's cost is its link's cost divided by its number of
users, and each of the two links contributes its cost exactly when used.

## References

* Éva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method",
  *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.3.1 and Figure 19.3(a).
* Tim Roughgarden and Éva Tardos, "Introduction to the Inefficiency of Equilibria",
  *Algorithmic Game Theory*, Cambridge University Press, 2007, Example 17.2.
* `AffineCongestionGame.sum_sum_uses` counts resource usage when summing the shares.
-/

namespace MathlibExt.GameTheory.PotentialGame.FairCostSharing

open Finset NoRegretDynamics
open MathlibExt.GameTheory.AffineCongestionGame (sum_sum_uses)

/-- **Budget balance of fair cost sharing.** With finite player and resource types, the sum
of player costs at `s` equals the total cost of the resources used at `s`. In particular,
if no resource is used, both costs are zero (Tardos and Wexler, §19.3.1). -/
public theorem socialCost_eq_networkCost {ι R : Type*} {S : ι → Type*}
    [Fintype ι] [Fintype R] [DecidableEq R] (G : FairCostSharing ι R S) (s : ∀ i, S i) :
    socialCost G.toCongestionGame.cost s = G.networkCost s := by
  simp only [socialCost, CongestionGame.cost]
  rw [sum_sum_uses, networkCost, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  change (G.toCongestionGame.load s e : ℝ) * (G.edgeCost e / G.toCongestionGame.load s e) = _
  by_cases he : 0 < G.toCongestionGame.load s e
  · have hn : (G.toCongestionGame.load s e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    rw [ite_eq_left he]
    field_simp
  · simp [Nat.eq_zero_of_not_pos he]

/-- **Two parallel links with fair cost sharing.** Each player chooses exactly one of the
links `false` and `true` of respective nonnegative costs `c₀` and `c₁` and splits its cost
with the other users (Roughgarden and Tardos, Example 17.2, with arbitrary link costs). -/
@[expose] public def parallelLinks (ι : Type*) (c₀ c₁ : ℝ) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) :
    FairCostSharing ι Bool (fun _ => Bool) where
  uses _ b := {b}
  edgeCost b := if b then c₁ else c₀
  edgeCost_nonneg b := by cases b <;> assumption

section ParallelLinks

variable {ι : Type*} [Fintype ι] {c₀ c₁ : ℝ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁)

private theorem parallelLinks_load (s : ι → Bool) (b : Bool) :
    (parallelLinks ι c₀ c₁ h₀ h₁).toCongestionGame.load s b = #{i | s i = b} := by
  simp only [CongestionGame.load, toCongestionGame, parallelLinks, mem_singleton, eq_comm]

/-- **Individual cost on parallel links.** For finitely many players, player `i` pays
its chosen link's cost divided by the number of players choosing that link. The divisor
is positive because it counts `i` itself. -/
public theorem parallelLinks_cost (s : ι → Bool) (i : ι) :
    (parallelLinks ι c₀ c₁ h₀ h₁).toCongestionGame.cost i s =
      (if s i then c₁ else c₀) / (#{j | s j = s i} : ℝ) := by
  rw [CongestionGame.cost]
  change (∑ b ∈ ({s i} : Finset Bool), (if b then c₁ else c₀) /
    (parallelLinks ι c₀ c₁ h₀ h₁).toCongestionGame.load s b) = _
  rw [sum_singleton, parallelLinks_load]

/-- **Social cost on parallel links.** For finitely many players, add the cost of the
`false` link if anyone chooses it and the cost of the `true` link if anyone chooses it.
An unused link contributes zero, including both links when there are no players. -/
public theorem parallelLinks_socialCost (s : ι → Bool) :
    socialCost (parallelLinks ι c₀ c₁ h₀ h₁).toCongestionGame.cost s =
      (if ∃ i, s i = false then c₀ else 0) + (if ∃ i, s i = true then c₁ else 0) := by
  rw [socialCost_eq_networkCost, networkCost, sum_filter, Fintype.sum_bool]
  simp only [parallelLinks_load, card_pos, filter_nonempty_iff, mem_univ, true_and]
  simp [parallelLinks, add_comm]

end ParallelLinks

end MathlibExt.GameTheory.PotentialGame.FairCostSharing
