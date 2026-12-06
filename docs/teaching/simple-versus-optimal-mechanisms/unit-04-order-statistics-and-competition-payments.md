# Unit 4. Order statistics and competition payments

[Course guide](README.md) · Previous: [Unit 3. Sale events, atoms and coupling](unit-03-sale-events-atoms-and-coupling.md) · Next: [Unit 5. Quantiles and revenue curves](unit-05-quantiles-and-revenue-curves.md)

## Learning objectives

1. Write the anonymous-reserve receipt as a function of the top two order statistics and derive
   $\mathrm{AR}(r) = r\Pr(Y_{(1)} \ge r) + \int_r^\infty \Pr(Y_{(2)} > t)\,dt$ for nonnegative
   independent values, with ties and atoms handled exactly.
2. Compute the law of the second-highest value of independent non-identical bidders from their CDFs.
3. Identify the second-price payment with the ATLAS `vickreyPrice` convention instead of
   introducing another one.
4. Use the beta law of uniform order statistics to compute no-reserve revenue for i.i.d. uniform bidders.

## Prerequisites

- [Unit 2](unit-02-benchmarks-as-mechanisms.md) (AR as a rule; Proposition 2.3), [Unit 3](unit-03-sale-events-atoms-and-coupling.md) (strict lower tails and atoms).
- Layer-cake formula: for $Z \ge 0$, $\mathbb{E}[Z] = \int_0^\infty \Pr(Z > s)\,ds$ (both sides may be $+\infty$).
- `ProbabilityTheory.hasLaw_orderStatistic_betaMeasure`; root `vickreyPrice`, `vickreyWinner`.

## Notes

### 4.1 The receipt in order statistics

Let $Y_{(1)} \ge Y_{(2)} \ge \dots$ be the values sorted with multiplicity, $Y_{(2)} = 0$ when
$n = 1$ (no competitor). By Proposition 2.3 the AR receipt with reserve $r \ge 0$ is

$$\mathrm{rec}^{AR}_r = r\,\mathbf{1}[Y_{(1)} \ge r > Y_{(2)}] + Y_{(2)}\,\mathbf{1}[Y_{(2)} \ge r]
= r\,\mathbf{1}[Y_{(1)} \ge r] + (Y_{(2)} - r)^+ .$$

The second form follows by adding and subtracting $r\mathbf{1}[Y_{(2)} \ge r]$ and noting
$\{Y_{(2)} \ge r\} \subseteq \{Y_{(1)} \ge r\}$. A tie at the top, $Y_{(1)} = Y_{(2)}$, gives price
$Y_{(1)}$, which the formula records.

**Proposition 4.1.** For independent nonnegative values and $r \ge 0$,

$$\mathrm{AR}(r) = r\Big(1 - \prod_i \mu_i((-\infty,r))\Big) + \int_r^\infty \Pr(Y_{(2)} > t)\,dt ,$$

where both sides are $+\infty$ together, and

$$\Pr(Y_{(2)} > t) = 1 - \prod_i G_i(t) - \sum_i (1 - G_i(t))\prod_{j \ne i} G_j(t).$$

*Proof.* Take expectations of the second form. The first term is Proposition 3.1. For the second,
layer cake applied to $(Y_{(2)} - r)^+$ gives $\int_0^\infty \Pr(Y_{(2)} - r > s)\,ds$, which is the
displayed integral after $t = r + s$. The event $\{Y_{(2)} \le t\}$ is the disjoint union of "all
values $\le t$" and, for each $i$, "$v_i > t$ and all others $\le t$"; independence gives the
products. $\square$

The CDF $G_i$ (not the strict lower tail) is right in the integrand because the event is
$Y_{(2)} > t$ with strict inequality; the strict lower tail is right in the first term because the
event is $Y_{(1)} \ge r$. J's Lemma 7 (p. 13) writes $p(1 - D_1(p))$ with $D_1(p) = \prod_i F_i(p)$;
the two agree when no law has an atom at $p$.

Integrability: $\mathrm{AR}(r) < \infty$ iff $\mathbb{E}[Y_{(2)}] < \infty$. For two i.i.d. values
with $\Pr(v > t) = t^{-1/2}$ on $[1,\infty)$, $\Pr(Y_{(2)} > t) = 1/t$ and $\mathrm{AR}(r) = \infty$
for every $r$; such instances are outside every ratio in this course.

### 4.2 Second price in ATLAS terms

For $n \ge 2$, `vickreyPrice b` is the maximum of the bids other than `vickreyWinner b`, which is
the least index attaining the maximum. As a multiset statement this is $Y_{(2)}$: removing one
copy of the maximum leaves the second-largest entry, whichever copy is removed. So the AR receipt
on a profile is $\max(r, \mathtt{vickreyPrice}\ b)$ when $\max_i b_i \ge r$ and $0$ otherwise;
the course uses this identity instead of a separate second-price definition. For $n = 1$,
`vickreyPrice` is $0$, matching $Y_{(2)} = 0$.

### 4.3 Uniform order statistics

For i.i.d. uniform $[0,1]$ values, the $(i+1)$-th smallest of $n$ has law $\mathrm{Beta}(i+1, n-i)$
(`hasLaw_orderStatistic_betaMeasure`, 0-based index $i$). The second-highest is index $i = n-2$,
law $\mathrm{Beta}(n-1, 2)$, mean $(n-1)/(n+1)$: the no-reserve second-price revenue.

## Boundary examples

1. **Reserve above every value**: revenue 0.
2. **Reserve at a top atom.** $B_2 = 2$ with probability $1/3$: reserve 2 sells to $B_2 = 2$ by
   the ties-buy rule. A rule that requires the value to exceed the reserve strictly collects 0.
3. **One bidder**: the integral vanishes and AR is a posted price.
4. **Infinite revenue**: the $t^{-1/2}$ tail above.

## Problems

**4.1 (short).** Independent $B_1 \in \{0, 1\}$ with $\Pr(B_1 = 1) = 1/2$ and $B_2 \in \{0, 2\}$ with
$\Pr(B_2 = 2) = 1/3$. Compute $\mathrm{AR}(r)$ for $r \in \{0, 1/2, 1, 2, 3\}$ both by enumerating
profiles and by Proposition 4.1.
Lean check: the test file
[`ReceiptExamples.lean`](../../../MathlibExtTest/GameTheory/MechanismDesign/ReceiptExamples.lean)
computes these five values, including the ties at $r = 1$ and $r = 2$.

**4.2 (short).** For three i.i.d. uniform $[0,1]$ bidders compute the no-reserve second-price revenue.

**4.3 (proof).** Prove Proposition 4.1 including the claim that both sides are infinite together.

**4.4 (proof).** Prove that for $n \ge 2$, `vickreyPrice b` equals the second-largest entry of `b`
counted with multiplicity.

**4.5 (higher level).** For two independent laws with CDFs $G_1, G_2$, show
$\Pr(Y_{(2)} > t) = (1 - G_1(t))(1 - G_2(t))$ and use it to compute $\mathrm{AR}(1)$ for
$G_1 = G_2 = $ equal-revenue law $1 - 1/t$ on $[1,\infty)$.
Lean check: the same test file
[`ReceiptExamples.lean`](../../../MathlibExtTest/GameTheory/MechanismDesign/ReceiptExamples.lean)
computes $\mathrm{AR}(1) = 2$ for two independent laws with tail $1/t$ on $[1, \infty)$ and shows
that each value has infinite mean.

## Worked solutions

**4.1.** Profiles and probabilities: $(1,2)$ $1/6$, $(1,0)$ $1/3$, $(0,2)$ $1/6$, $(0,0)$ $1/3$.
- $r = 0$: receipts $1, 0, 0, 0$ (second-highest value); $\mathrm{AR}(0) = 1/6$.
- $r = 1/2$: receipts $1, 1/2, 1/2, 0$; $\mathrm{AR} = 1/6 + 1/6 + 1/12 = 5/12$. Formula:
  $\tfrac12(1 - \tfrac12\cdot\tfrac23) = \tfrac13$; $\Pr(Y_{(2)} > t) = \tfrac12 \cdot \tfrac13 = \tfrac16$ for
  $t \in [1/2, 1)$ and $0$ after; integral $\tfrac1{12}$; total $\tfrac5{12}$.
- $r = 1$: receipts $1, 1, 1, 0$; $\mathrm{AR} = 2/3$. Formula: $1 \cdot (1 - \tfrac12\cdot\tfrac23) + 0$.
- $r = 2$: only $(\cdot,2)$ sells, at 2; $\mathrm{AR} = 2 \cdot \tfrac13 = \tfrac23$.
- $r = 3$: $0$.

**4.2.** $(n-1)/(n+1) = 1/2$.

**4.3.** In §4.1. Each of the two terms is nonnegative, the first is at most $r$, and the second is
$\mathbb{E}[(Y_{(2)} - r)^+]$, finite iff $\mathbb{E}[Y_{(2)}]$ is.

**4.4.** Let $m = \max_i b_i$ and $w$ = `vickreyWinner b`, so $b_w = m$. If another index $j$ has
$b_j = m$, then the maximum of the others is $m$, and the second-largest with multiplicity is also
$m$. Otherwise $m$ occurs once, the others are all $< m$, and their maximum is the second-largest
entry. The set of others is nonempty because $n \ge 2$.

**4.5.** $Y_{(2)} > t$ iff both values exceed $t$. For the equal-revenue law $1 - G(t) = 1/t$, so
$\Pr(Y_{(2)} > t) = t^{-2}$ on $[1,\infty)$. $\mathrm{AR}(1) = 1 \cdot 1 + \int_1^\infty t^{-2}\,dt = 2$.

## Lean cross-references (ATLAS at `94ece870`)

- `ProbabilityTheory.hasLaw_orderStatistic_betaMeasure` (module
  `MathlibExt/Probability/Distributions/BetaOrderStatistic.lean`): independent, each uniform on
  $[0,1]$, measurable; conclusion for every 0-based index.
- Root `vickreyWinner`, `vickreyPrice`, `vickreyWinner_max` (module
  `MathlibExt/GameTheory/Mechanisms/Vickrey.lean`).

### Companion proofs

[Public proof snapshot](README.md#companion-link-status), 2026-12-06 (UTC):

- [UniformTwoReserve](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/UniformTwoReserve.lean) ([PR #19117](https://github.com/facebookresearch/atlas-lean/pull/19117), merged 2026-12-04 as `8e1289d5`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.vickreyPrice_finTwo`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_reserveRevenue`. The first theorem holds at every two-bidder bid profile: the Vickrey (no-reserve) payment is the smaller of the two bids. The second is the instance with two bidders whose values are independent and uniform on $[0,1]$: for $0 \le r \le 1$ it computes the expected revenue of the second-price auction with reserve $r$ by integrating the actual winner’s payment under that law.
- [AnonymousReserveRevenue](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/AnonymousReserveRevenue.lean) ([PR #19319](https://github.com/facebookresearch/atlas-lean/pull/19319), merged 2026-12-05 as `0610bd7e`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveRevenue_eq`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.max_zero_vickreyPrice`. These cover the general class: for finitely many bidders, at least one, with independent values of arbitrary real laws and every reserve $r \ge 0$, the expected receipt of the second-price auction with reserve $r$ is $r\Pr(\text{highest bid} \ge r) + \int_r^\infty \Pr(\text{second-highest bid} > t)\,dt$, with both order statistics clamped below at 0. Revenue is taken in the extended nonnegative reals, so the identity holds even when the second-highest value has infinite mean. The second theorem, at every bid profile of at least one bidder, identifies the second-highest bid with the Vickrey price clamped at 0.
- [QuantileRankPrice](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/QuantileRankPrice.lean) ([PR #19444](https://github.com/facebookresearch/atlas-lean/pull/19444), merged 2026-12-06 as `8ae58884`): `MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.integral_vickreyPrice_eq_weighted_raw`, `MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.integrable_vickreyPrice_of_rawRegular`. For at least two i.i.d. nonnegative values, the first theorem expresses the runner-up payment as a weighted quantile integral, counting ties with multiplicity. The identity alone does not assert integrability. Raw regularity gives integrability even when a single value has infinite mean.
