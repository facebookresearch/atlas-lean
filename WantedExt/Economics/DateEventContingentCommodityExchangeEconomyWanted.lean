/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.FirstWelfare
public import Domains.Economics.SecondWelfareTheorem
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace MathlibExt.Economics

/-- A date-event contingent-commodity exchange economy embeds the supplied endowments and
utilities into the pure exchange economy on `(Fin L × N) → ℝ`, a commodity space of dimension
`L * Fintype.card N`. Consumers and date-1 states are finite and nonempty, and `L ≥ 1`.
The labeling `nodes` identifies `N` with either `Option S` (`none` is date 0 and `some s` is
state `s` at date 1) or `S` (a one-period economy without date-0 goods). Thus the date-0 node
is distinct from every date-1 state by construction: even if `S` itself contains an element
called `0`, the `Option S` labeling keeps date 0 (`none`) apart from every `some s`, avoiding
the `{0} ∪ S` collision of the naive union.

Returns an `ExchangeEconomy I (Fin L × N)` whose endowment is the supplied contingent
endowment `ω` and whose utility extends the supplied contingent utility `U` from the
consumption set to the full commodity space.

This construction uses the full nonnegative orthant as each consumer's consumption set.
Individual endowments lie in that set, and aggregate endowment is strictly positive in every
contingent coordinate. The resulting economy preserves each endowment and each utility on
this consumption set; its full-space utility extension is unrestricted outside the set.
These are conventions of this construction; the references below motivate contingent goods.

Sources: G. Debreu, *Theory of Value* (1959), Chapter 7, Sections 7.1–7.6, pp. 98–102;
K. J. Arrow, “The Role of Securities in the Optimal Allocation of Risk-bearing” (1964),
Section 1, pp. 91–93, https://doi.org/10.2307/2296188. -/
def_wanted dateEventContingentCommodityExchangeEconomy
    (I S N : Type*) [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] [Fintype N]
    (L : ℕ) (hL : 1 ≤ L) (nodes : (N ≃ Option S) ⊕ (N ≃ S))
    (ω : I → SecondWelfareTheorem.consumptionSet (Fin L × N))
    (haggregate : ∀ c : Fin L × N, 0 < ∑ i, (ω i).val c)
    (U : I → SecondWelfareTheorem.consumptionSet (Fin L × N) → ℝ) :
    {E : ExchangeEconomy I (Fin L × N) //
      (∀ i, E.endowment i = (ω i).val) ∧
      ∀ i (x : SecondWelfareTheorem.consumptionSet (Fin L × N)), E.utility i x.val = U i x}

end MathlibExt.Economics
