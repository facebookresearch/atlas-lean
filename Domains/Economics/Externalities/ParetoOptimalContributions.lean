/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.DiscountedRepeatedGame
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith

/-!
# Strategies that keep total contributions at the optimum cannot be Pareto-improved

In the repeated public good game of Heitzig, Lessmann and Zou, every player's period payoff is
its benefit from the total contribution minus its cost. When the players share a total cost
function, the players' period payoffs add up to the total benefit minus the total cost of the
total contribution, which the target total contribution `Q⋆` maximizes. Every player values a
play by its weighted payoff, a sum of its period payoffs with positive weights. So a strategy
profile that keeps the total contribution at `Q⋆` in every period cannot be Pareto-improved
among the strategy profiles whose weighted series converge absolutely: no such profile gives
every player at least the same weighted payoff and some player more.

## Main results

* `weightedPayoff_eq_of_le_of_total_eq`: the statement above, after any public history.

## Implementation notes

The theorem is stated for benefit functions, cost functions of the contribution profile and a
total cost function with only the hypotheses it uses: the players share the total cost, and
`Q⋆` maximizes the total period payoff. It needs none of the other conditions of the source's
model. Strategy profiles, public histories and the play after a history are the library's
`DiscountedRepeatedGame.Policy`, `DiscountedRepeatedGame.History` and
`DiscountedRepeatedGame.historyAt` for real contributions. Payoffs are sums weighted by positive
weights and assumed summable; `DiscountedRepeatedGame.value`, which normalizes discounted payoffs
for bounded stage payoffs, does not apply, as the period payoffs need not be bounded.

Public helpers: `periodPayoff` and `weightedPayoff`.

## References

* J. Heitzig, K. Lessmann and Y. Zou, *Self-enforcing strategies to deter free-riding in the
  climate change mitigation game and other repeated public good games*, Proc. Natl. Acad. Sci.
  USA 108(38) (2011), 15739–15744, https://doi.org/10.1073/pnas.1106265108.
-/

@[expose] public section

namespace Domains.Economics.LinearCompensation

open MathlibExt.GameTheory.DiscountedRepeatedGame

variable {ι : Type*} [Fintype ι]

-- Player `i`'s period payoff at the contribution profile `q`: its benefit `f i` of the total
-- contribution minus its cost `c i q`.
def periodPayoff (f : ι → ℝ → ℝ) (c : ι → (ι → ℝ) → ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  f i (∑ j, q j) - c i q

-- Player `i`'s weighted payoff from the play of `σ` after the public history `h`: the sum over
-- `r` of `w r` times its period payoff `r` periods after `h`. A series that is not summable sums
-- to `0` (`tsum`).
noncomputable def weightedPayoff (f : ι → ℝ → ℝ) (c : ι → (ι → ℝ) → ℝ) (w : ℕ → ℝ)
    (σ : Policy (fun _ : ι => ℝ)) (h : History (fun _ : ι => ℝ)) (i : ι) : ℝ :=
  ∑' r, w r * periodPayoff f c (σ (historyAt σ h r)) i

-- With full cost sharing, the period payoffs add up to the total benefit minus the total cost.
private theorem sum_periodPayoff {f : ι → ℝ → ℝ} {c : ι → (ι → ℝ) → ℝ} {g : ℝ → ℝ}
    (hshare : ∀ q : ι → ℝ, ∑ i, c i q = g (∑ i, q i)) (q : ι → ℝ) :
    ∑ i, periodPayoff f c q i = ∑ i, f i (∑ j, q j) - g (∑ j, q j) := by
  simp only [periodPayoff, Finset.sum_sub_distrib, hshare]

/-- **Strategies that keep total contributions at the optimum cannot be Pareto-improved.** Let
finitely many players `i` have benefit functions `f i` of the total contribution and cost
functions `c i` of the contribution profile, and let the players share the total cost function
`g`: `∑ i, c i q = g (∑ i, q i)` for every contribution profile `q`. Let `Q⋆` maximize the
total period payoff `∑ i, f i Q - g Q`. After a public history `h`, every player values the play
of a strategy profile by its weighted payoff: the sum over `r` of `w r` times its period payoff
`f i Q - c i q` at the profile `q`, with total `Q`, played `r` periods after `h`, with weights
`w r > 0`. Let `σ` be a strategy profile under which the total contribution is `Q⋆` in every
period after `h`, let `τ` be any strategy profile, and let every player's weighted series under
`σ` and under `τ` be summable, that is, absolutely convergent. If every player's weighted
payoff under `τ` is at least its weighted payoff under `σ`, then the two are equal for every
player.

Source's version: in the source, the benefit functions `f i` are increasing, zero at `0` and
have nonincreasing marginal benefits; the total cost `g` is nonnegative, nondecreasing and zero
at `0`, has nondecreasing marginal costs, and is shared so as to equalize marginal costs; and
`Q⋆` maximizes the total payoff (Eq. 1). There the source argues that no strategy profile
achieves a higher total payoff than `σ` from that period on, whether one period's payoffs or
discounted payoffs are counted, so that any profile giving some player a different payoff gives
some player a strictly smaller one. The theorem keeps only the full sharing of the total cost and
the optimality of `Q⋆`; the positive weights and the convergence of the series are introduced
here.

Source: J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in
the climate change mitigation game and other repeated public good games", Proc. Natl. Acad. Sci.
USA 108 (2011) 15739–15744 (the version read: the published version on PubMed Central,
PMC3179122), "Framework", "The Public Good Game" (the sharing of total costs and the optimal
total contribution, Eq. 1), and "Results", "Avoiding Renegotiations". -/
theorem weightedPayoff_eq_of_le_of_total_eq {f : ι → ℝ → ℝ} {c : ι → (ι → ℝ) → ℝ}
    {g : ℝ → ℝ} {QStar : ℝ} {w : ℕ → ℝ} (hshare : ∀ q : ι → ℝ, ∑ i, c i q = g (∑ i, q i))
    (hopt : ∀ Q, ∑ i, f i Q - g Q ≤ ∑ i, f i QStar - g QStar) (hw : ∀ r, 0 < w r)
    {σ τ : Policy (fun _ : ι => ℝ)} {h : History (fun _ : ι => ℝ)}
    (hσ : ∀ r, ∑ i, σ (historyAt σ h r) i = QStar)
    (hsσ : ∀ i, Summable fun r => w r * periodPayoff f c (σ (historyAt σ h r)) i)
    (hsτ : ∀ i, Summable fun r => w r * periodPayoff f c (τ (historyAt τ h r)) i)
    (hle : ∀ i, weightedPayoff f c w σ h i ≤ weightedPayoff f c w τ h i) (i : ι) :
    weightedPayoff f c w τ h i = weightedPayoff f c w σ h i := by
  -- The players' weighted payoffs under `τ` add up to at most those under `σ`.
  have hsum : ∑ j, weightedPayoff f c w τ h j ≤ ∑ j, weightedPayoff f c w σ h j := by
    simp only [weightedPayoff]
    rw [← Summable.tsum_finsetSum fun j _ => hsτ j, ← Summable.tsum_finsetSum fun j _ => hsσ j]
    refine Summable.tsum_le_tsum (fun r => ?_) (summable_sum fun j _ => hsτ j)
      (summable_sum fun j _ => hsσ j)
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_periodPayoff hshare, sum_periodPayoff hshare,
      hσ r]
    exact mul_le_mul_of_nonneg_left (hopt _) (hw r).le
  -- So no player's weighted payoff can rise.
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.2 (hle j))).1
    (le_antisymm (by rw [Finset.sum_sub_distrib]; linarith) (Finset.sum_nonneg fun j _ =>
      sub_nonneg.2 (hle j))) i (Finset.mem_univ i)
  linarith

end Domains.Economics.LinearCompensation
