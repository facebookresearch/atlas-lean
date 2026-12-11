/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.GameTheory.QualityDisclosure

/-- **Quality disclosure with a reputational penalty.** The high-quality state has prior
probability $p$. A sale in that state generates seller margin $g$ and buyer surplus $u$.
Selling a low-quality item brings margin $b$ and buyer loss $v$; misrepresenting a sold
low-quality item costs the seller $R$. Margins are measured relative to keeping the item.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.3, Example 6.3.1, pp. 123–124, for the fish market;
the parameterized formulation is given here. -/
structure Market where
  /-- **Good-quality probability.** The prior mass on the high-quality state.

  Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
  Authors’ version of 13 December 2016, §6.3, Example 6.3.1, p. 123, fixes the fresh-fish
  probability at $2/3$. The variable prior is introduced here. -/
  p : ℝ
  /-- **Good-quality sale margin.** The seller's gain relative to keeping a high-quality item.

  Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
  Authors’ version of 13 December 2016, §6.3, Figure 6.10, p. 124, gives the seller six on a fresh
  sale and zero without that sale. The general margin relative to no sale is introduced here. -/
  g : ℝ
  /-- **Low-quality sale margin.** The seller's gain relative to keeping a low-quality item,
  ignoring any loss of reputation.

  Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
  Authors’ version of 13 December 2016, §6.3, Example 6.3.1 and Figure 6.10, pp. 123–124, give the
  seller six for an honestly sold old fish and minus six for an unsold one. The twelve-unit
  difference, before any reputation loss, is the numerical case of the free margin used here. -/
  b : ℝ
  /-- **Good purchase surplus.** The buyer's net gain from buying the high-quality item.

  Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
  Authors’ version of 13 December 2016, §6.3, Example 6.3.1 and Figure 6.10, pp. 123–124, give the
  buyer net gain three on a fresh purchase. Treating the surplus as a parameter is the formulation
  here. -/
  u : ℝ
  /-- **Bad purchase loss.** The amount lost by a buyer who acquires the low-quality item.

  Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
  Authors’ version of 13 December 2016, §6.3, Figure 6.10, p. 124, gives buyer payoff minus twelve
  on an old purchase. The field here is the loss amount, with its sign reversed when forming
  payoffs. -/
  v : ℝ
  /-- **Misrepresentation penalty.** The seller loses this amount on a completed low-quality sale
  following a high report.

  Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
  authors' version of December 13, 2016, §6.3, Example 6.3.1, pp. 123–124. -/
  R : ℝ

/-- **Ex ante payoffs from reports and purchasing decisions.** The high type reports high.
The Boolean $m$ is the low type's report ($\mathsf{true}$ for high); $h,l$ specify whether
the buyer buys following high and low reports respectively. Each side's payoff is the prior
average of the two state payoffs relative to no trade.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.3, Example 6.3.1 and Figure 6.10, pp. 123–124, give
terminal and expected payoffs in the numerical fish market. The formula for variable margins,
measured relative to no trade, is defined here. -/
noncomputable def Market.pay (M : Market) (m h l : Bool) : ℝ × ℝ :=
  let sale := if m then h else l
  (M.p * (if h then M.g else 0) +
    (1-M.p) * (if sale then M.b - (if m then M.R else 0) else 0),
   M.p * (if h then M.u else 0) - (1-M.p) * (if sale then M.v else 0))

/-- **Pure reporting and purchase equilibrium.** Neither changing the seller's report for
low quality nor replacing the buyer's pair of purchase decisions raises that side's payoff.
The buyer may change both decisions, including the one following an unused report.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.3, Example 6.3.1, pp. 123–124, for the signaling
model; the four contingent buyer plans are retained here. -/
def Market.IsEquilibrium (M : Market) (m h l : Bool) : Prop :=
  (∀ s, (M.pay s h l).1 ≤ (M.pay m h l).1) ∧
    ∀ x y, (M.pay m x y).2 ≤ (M.pay m h l).2

/-- **Reputation threshold for truthful trade.** Suppose each quality occurs with positive
probability, an accurately reported good item benefits the buyer, buying bad quality is
costly, selling a low-quality item has a positive margin $b>0$, and buying without information
has negative expected surplus. Pooling on high with no purchase is always an equilibrium. The
only other possible equilibrium is honest reporting and purchase only after a high report: it
exists exactly when the penalty covers the seller's low-quality margin.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.3, Example 6.3.1, pp. 123–124, for the cutoff of
12 in the specified market; the general threshold and full buyer-plan check are proved here. -/
theorem Market.equilibrium_iff (M : Market) (hp : 0 < M.p) (hp' : M.p < 1)
    (hb : 0 < M.b) (hu : 0 < M.u) (hv : 0 < M.v) (hpool : M.p * M.u < (1 - M.p) * M.v)
    (m h l : Bool) : M.IsEquilibrium m h l ↔
    (m = true ∧ h = false ∧ l = false) ∨ (m = false ∧ h = true ∧ l = false ∧ M.b ≤ M.R) := by
  have hprob : 0 < 1-M.p := sub_pos.mpr hp'
  have hbuy := mul_pos hp hu
  have hskip := mul_pos hprob hv
  have hsell := mul_pos hprob hb
  have thresh : (1-M.p)*(M.b-M.R) ≤ 0 ↔ M.b ≤ M.R := by
    constructor
    · intro h; exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h hprob)
    · intro h; exact mul_nonpos_of_nonneg_of_nonpos hprob.le (sub_nonpos.mpr h)
  cases m <;> cases h <;> cases l <;>
    simp [Market.IsEquilibrium, Market.pay, Bool.forall_bool, hpool.not_ge, hpool.le,
      hbuy.le, hbuy.not_ge, hskip.le, hskip.not_ge, hsell.not_ge, add_nonneg hbuy.le hskip.le,
      thresh]

/-- **Truthful trade at the fish-market threshold.** With the specified fish values and prior,
truthful reports followed by purchase only on a high report give a pure equilibrium precisely
for $R\ge 12$. Relative to no trade, this profile raises the seller's expected payoff by four
and the buyer's by two.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.3, Example 6.3.1, p. 124, gives the cutoff of twelve and
expected payoff pairs $(2,2)$ for truthful trade and $(-2,0)$ for no trade. The shifted pairs
relative to the latter baseline are derived here. -/
theorem truthful_trade_threshold (R : ℝ) : let M : Market := ⟨2 / 3, 6, 12, 3, 12, R⟩
    (M.IsEquilibrium false true false ↔ 12 ≤ R) ∧ M.pay false true false = (4, 2) ∧
      M.pay true false false = (0, 0) := by
  intro M
  constructor
  · rw [M.equilibrium_iff] <;> norm_num [M]
  · norm_num [Market.pay, M]

end MathlibExt.GameTheory.QualityDisclosure
