/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.GameTheory.BayesianInterimUtility
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Bayesian cost games with independent finite types

A finite set of players has independent finite types, type-independent action sets, and
real costs depending only on the player's own type and the realized action profile.
We define the product prior, interim cost of a pure action, pure Bayes–Nash equilibrium,
and ex-post social cost. The interim law fixes the player's type and leaves the other
marginals unchanged, so best responses are required even at zero-mass types.

Unlike `BayesianGame`, the model requires neither finite actions nor positive type marginals.
When an existing `BayesianGame` has the product prior and utilities equal to the negatives of
the costs, `IndependentBayesianCostGame.isPureBayesNash_iff_isBayesNash` proves that the two
equilibrium predicates agree.

## References

* Tim Roughgarden, *The Price of Anarchy in Games of Incomplete Information*, ACM Transactions on
  Economics and Computation 3(1), 2015, pp. 1–20, §2.1, equation (1).
  https://doi.org/10.1145/2737816. We use pure strategies, independent types, fixed action sets,
  cost minimization, and the sum of costs as the social objective.
* Vasilis Syrgkanis and Éva Tardos, *Composable and Efficient Mechanisms*, STOC 2013,
  pp. 211–220, §4, “Incomplete Information Setting”. https://doi.org/10.1145/2488608.2488635.
-/

public section

open scoped BigOperators
open Finset

namespace MathlibExt.GameTheory

/-- **Bayesian cost game with independent finite types.** There are finitely many players `ι`,
each with a finite type set `Θ i` and a fixed, not necessarily finite action set `S i`.
Types are drawn independently from the `PMF` marginals `prior i`, which may have zero masses.
Player `i`'s real cost depends on its own type and the whole action profile.
This is the fixed-action, independent-type cost model of Roughgarden, §2.1. -/
structure IndependentBayesianCostGame (ι : Type*) (Θ S : ι → Type*)
    [Fintype ι] [∀ i, Fintype (Θ i)] where
  /-- The marginal law of each player's type. -/
  prior : ∀ i, PMF (Θ i)
  /-- The cost of a player at its own type and a realized action profile. -/
  cost : ∀ i, Θ i → (∀ j, S j) → ℝ

namespace IndependentBayesianCostGame

variable {ι : Type*} {Θ S : ι → Type*} [Fintype ι] [∀ i, Fintype (Θ i)]
  (G : IndependentBayesianCostGame ι Θ S)

/-- **Ex-post social cost.** At type profile `θ` and action profile `a`, sum the cost of each
player at its realized type and the given action profile. The sum is zero with no players. -/
@[expose] noncomputable def socialCost (θ : ∀ i, Θ i) (a : ∀ i, S i) : ℝ :=
  ∑ i, G.cost i (θ i) a

/-- **Social cost as a sum.** At a fixed type and action profile the summands are the costs at
those profiles, with no weighting by the prior. -/
theorem socialCost_eq_sum (θ : ∀ i, Θ i) (a : ∀ i, S i) :
    G.socialCost θ a = ∑ i, G.cost i (θ i) a := rfl

variable [DecidableEq ι]

private noncomputable def productPrior (p : ∀ i, PMF (Θ i)) : PMF (∀ i, Θ i) :=
  PMF.ofFintype (fun θ ↦ ∏ i, p i (θ i)) <| by
    rw [← Fintype.prod_sum]
    have h (i : ι) : ∑ t, p i t = 1 := (tsum_fintype _).symm.trans (p i).tsum_coe
    simp only [h, prod_const_one]

/-- **Joint type prior.** For a finite player set and finite type sets, the law on profiles is the
product of the individual type laws. The empty profile has mass one when there are no players. -/
noncomputable def jointPrior : PMF (∀ i, Θ i) :=
  productPrior G.prior

/-- **Product mass.** The joint mass of each type profile is the product of its coordinate masses,
including when some of those masses are zero. -/
theorem jointPrior_apply (θ : ∀ i, Θ i) : G.jointPrior θ = ∏ j, G.prior j (θ j) := by
  rw [jointPrior, productPrior, PMF.ofFintype_apply]

/-- **Interim cost of a pure action.** At own type `t`, play action `a` and let each other player
`j` use `s j` at its independently drawn type. Average the cost over these other types, keeping
`t` fixed even if it has zero prior mass. With no other players the expectation is the cost of
playing `a` at `t`. -/
noncomputable def interimCost (s : ∀ i, Θ i → S i) (i : ι) (t : Θ i) (a : S i) : ℝ :=
  ∑ θ, (productPrior (Function.update G.prior i (PMF.pure t)) θ).toReal *
    G.cost i t (Function.update (fun j ↦ s j (θ j)) i a)

private theorem fixedPrior_apply (i : ι) (t : Θ i) [DecidableEq (Θ i)] (θ : ∀ j, Θ j) :
    productPrior (Function.update G.prior i (PMF.pure t)) θ =
      if θ i = t then ∏ j ∈ univ.erase i, G.prior j (θ j) else 0 := by
  rw [productPrior, PMF.ofFintype_apply, ← mul_prod_erase _ _ (mem_univ i),
    Function.update_self]
  have hprod : (∏ j ∈ univ.erase i, (Function.update G.prior i (PMF.pure t)) j (θ j)) =
      ∏ j ∈ univ.erase i, G.prior j (θ j) :=
    prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hprod, PMF.pure_apply]
  split <;> simp

/-- **Interim cost as an opponents' product expectation.** Sum over profiles with `θ i = t`,
weighting each term by the product of the masses at all coordinates other than `i`.
The action at `i` is replaced by `a`, with every other action given by the plan `s`. -/
theorem interimCost_eq_sum (s : ∀ i, Θ i → S i) (i : ι) (t : Θ i) [DecidableEq (Θ i)] (a : S i) :
    G.interimCost s i t a = ∑ θ ∈ univ.filter (fun θ : ∀ j, Θ j ↦ θ i = t),
      (∏ j ∈ univ.erase i, G.prior j (θ j)).toReal *
        G.cost i t (Function.update (fun j ↦ s j (θ j)) i a) := by
  rw [interimCost, sum_filter]
  refine sum_congr rfl fun θ _ ↦ ?_
  rw [fixedPrior_apply]
  split <;> simp

/-- **Pure Bayes–Nash equilibrium.** A pure plan `s` assigns an action to each type of each
player. It is an equilibrium if `s i t` minimizes interim expected cost over the entire fixed
action set `S i` for every player `i` and every type `t`, even those with zero prior mass.
This is the independent, pure-strategy cost version of Roughgarden, §2.1, equation (1). -/
def IsPureBayesNash (s : ∀ i, Θ i → S i) : Prop :=
  ∀ i t, IsMinOn (G.interimCost s i t) Set.univ (s i t)

/-- **Interim best responses.** A pure plan is a Bayes–Nash equilibrium exactly when no unilateral
change to any single action lowers a type's interim cost, including at zero-mass types. -/
theorem isPureBayesNash_iff (s : ∀ i, Θ i → S i) :
    G.IsPureBayesNash s ↔ ∀ i t (a : S i), G.interimCost s i t (s i t) ≤ G.interimCost s i t a := by
  simp [IsPureBayesNash, isMinOn_iff]

private theorem sum_opponents_mass_one (i : ι) (t : Θ i) [DecidableEq (Θ i)] :
    ∑ θ ∈ univ.filter (fun θ : ∀ j, Θ j ↦ θ i = t),
      (∏ j ∈ univ.erase i, G.prior j (θ j)).toReal = 1 := by
  let p := productPrior (Function.update G.prior i (PMF.pure t))
  have hsum : ∑ θ, p θ = 1 := (tsum_fintype _).symm.trans p.tsum_coe
  have hp : ∑ θ, (p θ).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun θ _ ↦ p.apply_ne_top θ), hsum, ENNReal.toReal_one]
  rw [← hp, sum_filter]
  refine sum_congr rfl fun θ _ ↦ ?_
  rw [show p θ = _ from G.fixedPrior_apply i t θ]
  split <;> simp

variable [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (S i)]
  (B : BayesianGame ι Θ S) (hprior : ∀ θ, B.prior θ = (G.jointPrior θ).toReal)
  (hutility : ∀ i θ a, B.utility i θ a = -G.cost i (θ i) a)

include hprior

private theorem prior_factor (i : ι) (t : Θ i) (θ : ∀ j, Θ j) (ht : θ i = t) :
    B.prior θ = (G.prior i t).toReal * (∏ j ∈ univ.erase i, G.prior j (θ j)).toReal := by
  rw [hprior, jointPrior_apply, ← mul_prod_erase _ _ (mem_univ i), ENNReal.toReal_mul, ht]

private theorem marginal_eq (i : ι) (t : Θ i) : B.marginal i t = (G.prior i t).toReal := by
  unfold BayesianGame.marginal
  calc
    _ = ∑ θ ∈ univ.filter (fun θ : ∀ j, Θ j ↦ θ i = t),
        (G.prior i t).toReal * (∏ j ∈ univ.erase i, G.prior j (θ j)).toReal :=
      sum_congr rfl fun θ hθ ↦ G.prior_factor B hprior i t θ (mem_filter.mp hθ).2
    _ = _ := by rw [← mul_sum, G.sum_opponents_mass_one, mul_one]

include hutility

private theorem condInterim_update_eq (s : ∀ i, Θ i → S i) (i : ι) (t : Θ i) (a : S i) :
    B.condInterim (Function.update s i (fun _ ↦ a)) i t = -G.interimCost s i t a := by
  apply mul_right_cancel₀ (b := B.marginal i t) (ne_of_gt (B.marginal_pos i t))
  rw [B.condInterim_mul_marginal_eq_sum, G.marginal_eq B hprior, G.interimCost_eq_sum,
    ← sum_neg_distrib, sum_mul]
  refine sum_congr rfl fun θ hθ ↦ ?_
  have ht := (mem_filter.mp hθ).2
  rw [G.prior_factor B hprior i t θ ht, hutility, ht, ← BayesianGame.update_action_eq]
  simp only [mul_neg, neg_mul]
  ac_rfl

/-- **Agreement with Bayesian Nash equilibrium in the shared setting.** For finite action sets,
let `B` be a `BayesianGame` whose common prior is the product prior of `G` (as real masses) and
whose utilities are the negatives of `G`'s costs. The positive type marginals required by `B`
allow conditioning, and its Bayesian Nash equilibria are exactly the pure Bayes–Nash equilibria
of `G`. -/
theorem isPureBayesNash_iff_isBayesNash (s : ∀ i, Θ i → S i) :
    G.IsPureBayesNash s ↔ B.IsBayesNash s := by
  rw [G.isPureBayesNash_iff, B.isBayesNash_iff]
  refine forall_congr' fun i ↦ forall_congr' fun t ↦ forall_congr' fun a ↦ ?_
  have hbase : B.condInterim s i t = -G.interimCost s i t (s i t) := by
    rw [← G.condInterim_update_eq B hprior hutility]
    apply B.condInterim_congr
    intro θ hθ
    rw [← BayesianGame.update_action_eq, ← (mem_filter.mp hθ).2, Function.update_eq_self]
  rw [G.condInterim_update_eq B hprior hutility, hbase, neg_le_neg_iff]

end IndependentBayesianCostGame

end MathlibExt.GameTheory
