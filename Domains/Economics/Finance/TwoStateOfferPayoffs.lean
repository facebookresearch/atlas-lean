/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Payoffs in the two-state offer game

At a price of $3/2$, an asset worth $\theta \in \{0,2\}$ to the seller is worth $\theta+1$
to the buyer. The seller keeps the asset when no trade takes place; the buyer then gets
zero. The buyer evaluates an offer under the fair prior, while the seller's expected wealth
can be evaluated under either the prior or a belief concentrated on one state.

## References

* ATLAS roadmap, *Information can harm a seller when the buyer responds to it*, the
  opening two-state example.
-/

@[expose] public section

namespace MathlibExt.Economics.Finance.ValueOfInformation

open MathlibExt.Probability.FiniteProbability (expectation expectation_eq_dotProduct)

local notation "sellerValue" => (![0, 2] : Fin 2 → ℝ)

/-- **Buyer's gain from offering in the two-state game.** The asset has equally likely values
$0$ and $2$ to the seller and values $1$ and $3$ to the buyer. If the seller accepts an offer at
price $3/2$ with probabilities `a₀` and `a₂` in the respective states, the buyer earns the
asset's value minus the price on acceptance and zero otherwise. The finite expectation is
algebraically defined on all real inputs and models probabilities when both are in $[0,1]$. -/
noncomputable def buyerOfferGain (a₀ a₂ : ℝ) : ℝ :=
  expectation (fun _ => 1 / 2) (fun θ => ![a₀, a₂] θ * (sellerValue θ + 1 - 3 / 2))

/-- **Seller's wealth in the two-state game.** The high state $\theta=2$ has weight `p` and the
low state $\theta=0$ has weight `1-p`. With trade rates `t₀` and `t₂` in the respective states,
the seller receives $3/2$ if trade occurs and keeps her asset worth $\theta$ otherwise.
The expression is defined on all reals; the probability interpretation requires `p`, `t₀`,
and `t₂` in $[0,1]$. -/
noncomputable def sellerTradeWealth (p t₀ t₂ : ℝ) : ℝ :=
  expectation ![1 - p, p] (fun θ => sellerValue θ + ![t₀, t₂] θ * (3 / 2 - sellerValue θ))

/-- **Buyer gain by state.** For real acceptance rates `a₀` and `a₂`, expanding the fair-prior
expectation gives the buyer's offer gain $(3a₂-a₀)/4$. -/
theorem buyerOfferGain_eq (a₀ a₂ : ℝ) : buyerOfferGain a₀ a₂ = (3 * a₂ - a₀) / 4 := by
  norm_num [buyerOfferGain, expectation_eq_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

/-- **Seller wealth by state.** For real inputs `p`, `t₀` and `t₂`, the seller's wealth is
$(1-p)(3t₀/2)+p(2-t₂/2)$: the low state's no-trade wealth is zero, whereas the high state's
no-trade wealth is two. -/
theorem sellerTradeWealth_eq (p t₀ t₂ : ℝ) :
    sellerTradeWealth p t₀ t₂ = (1 - p) * (3 * t₀ / 2) + p * (2 - t₂ / 2) := by
  norm_num [sellerTradeWealth, expectation_eq_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

end MathlibExt.Economics.Finance.ValueOfInformation
