# Unit 3. Sale events, atoms and coupling

[Course guide](README.md) · Previous: [Unit 2. Benchmarks as mechanisms](unit-02-benchmarks-as-mechanisms.md) · Next: [Unit 4. Order statistics and competition payments](unit-04-order-statistics-and-competition-payments.md)

## Learning objectives

1. Derive the expected receipt of an anonymous price $p$ under an independent product law,
   $p\,(1 - \prod_i \mu_i((-\infty, p)))$, from the definition of the receipt as a function on
   profiles.
2. Explain why the factor is the strict lower tail $\mu_i((-\infty,p))$, and recover the familiar
   $1 - \prod_i G_i(p)$ exactly where no marginal has an atom at $p$.
3. Prove that raising values coordinatewise cannot lower a nonnegative posted-price receipt, and
   give the counterexample at a negative price.
4. Compute receipts for independent non-identical discrete laws by hand.

## Prerequisites

- [Unit 1](unit-01-bayesian-environment-and-incentives.md) (independence), [Unit 2](unit-02-benchmarks-as-mechanisms.md) (Proposition 2.2: the AP receipt is $p\mathbf{1}[\max_i v_i \ge p]$).
- Mathlib: `MeasureTheory.Measure.pi_pi` (measure of a box under a finite product),
  `ProbabilityTheory.cdf_eq_real` (the CDF is the measure of $(-\infty, x]$, i.e. `Iic`).

## Notes

### 3.1 The receipt identity

Define $\mathrm{rec}_p(v) = p \cdot \mathbf{1}[\exists i,\ p \le v_i]$.

**Proposition 3.1.** For probability laws $\mu_1,\dots,\mu_n$ on $\mathbb{R}$ and any $p \in \mathbb{R}$,

$$\int \mathrm{rec}_p \, d\Big(\bigotimes_i \mu_i\Big) = p\Big(1 - \prod_{i} \mu_i((-\infty, p))\Big).$$

*Proof.* The no-sale event is the box $\prod_i (-\infty, p)$, which is measurable, and its
product measure is $\prod_i \mu_i((-\infty,p))$ by `Measure.pi_pi`. The sale event is its
complement, so it has probability $1 - \prod_i \mu_i((-\infty,p))$, and $\mathrm{rec}_p$ is $p$
times its indicator. $\square$

No density, regularity, identical distribution or continuity is used. For $n = 0$ the product is
empty, equal to 1, and the receipt is 0 at every $p$: no bidder, no sale.

Since $\mu_i((-\infty, p)) = G_i(p) - \mu_i(\{p\})$, the familiar formula $p(1 - \prod_i G_i(p))$
is correct at $p$ exactly when $\prod_i \mu_i((-\infty,p)) = \prod_i G_i(p)$, in particular when no
$\mu_i$ has an atom at $p$. Many papers write $F_i(p)$ in this formula; at an atom the correct
factor under the ties-buy rule is the left limit.

### 3.2 Coupling

**Proposition 3.2.** If $p \ge 0$ and $v \le w$ coordinatewise, then $\mathrm{rec}_p(v) \le \mathrm{rec}_p(w)$.
Consequently, if $\mu_i$ is first-order stochastically dominated by $\nu_i$ for each $i$, then
$\int \mathrm{rec}_p\, d\bigotimes\mu_i \le \int \mathrm{rec}_p\, d\bigotimes\nu_i$ for every $p \ge 0$.

*Proof.* If $v$ sells, some $v_i \ge p$, then $w_i \ge v_i \ge p$ and $w$ sells; both receipts are
$p$. If $v$ does not sell its receipt is $0 \le \mathrm{rec}_p(w)$ because $p \ge 0$. For the
second claim, couple each pair by quantiles, $X_i = G_{\mu_i}^{-1}(U_i)$, $Y_i = G_{\nu_i}^{-1}(U_i)$
with independent uniform $U_i$, so $X_i \le Y_i$ almost surely, and integrate. $\square$

At $p < 0$ monotonicity fails: with one bidder and $p = -1$, raising the value from $-2$ to $0$
changes the receipt from $0$ to $-1$. Negative prices never help a seller facing nonnegative
values, so the optimization in later units ranges over $p \ge 0$; the counterexample shows the
hypothesis is used.

## Boundary examples

1. **Unit point mass at the price sells.** $\mu = \delta_3$, $p = 3$: receipt 3 with probability 1.
   The right-continuous CDF gives $G(3) = 1$ and the formula $3(1 - G(3)) = 0$, which is wrong.
2. **A common bit breaks the product.** Unit 1, Problem 1.2.
3. **Atom in one of two laws.** $X_1 \sim U[0,1]$, $X_2$ equal to $1/2$ or $1$ with probability
   $1/2$ each, $p = 1/2$: the strict refusal probability of $X_2$ is $0$, so the item sells surely
   and the receipt is $1/2$. Plugging the CDF values gives $\tfrac12(1 - \tfrac12 \cdot \tfrac12) = \tfrac38$.

## Problems

**3.1 (short).** Compute the expected AP receipt at $p = 4$ for independent $X \in \{1, 4\}$ and
$Y \in \{2, 5\}$, each value with probability $1/2$, once by enumerating profiles and once by
Proposition 3.1.

**3.2 (short).** For Boundary example 3, compute the receipt at every $p \in [0, 1]$ and find the
best price.
Lean check: the test file
[`ReceiptExamples.lean`](../../../MathlibExtTest/GameTheory/MechanismDesign/ReceiptExamples.lean)
computes this receipt at every price $p \ge 0$ and proves that the best receipt $1/2$ is reached
exactly at $p = 1/2$ and $p = 1$.

**3.3 (proof).** Prove Proposition 3.1, including the case $n = 0$.

**3.4 (proof).** Prove Proposition 3.2 and show that the hypothesis $p \ge 0$ cannot be dropped.

**3.5 (higher level).** Give independent non-identical laws $\mu_1, \mu_2$ and a price $p$ at which
$p(1 - G_1(p) G_2(p))$ underestimates the true receipt by exactly half.

## Worked solutions

**3.1.** Profiles $(1,2), (1,5), (4,2), (4,5)$, each with probability $1/4$; the price 4 sells in
the last three (in $(4,2)$ by the tie). Receipt $4 \cdot \tfrac34 = 3$. Proposition 3.1:
$\Pr(X < 4) = \tfrac12$, $\Pr(Y < 4) = \tfrac12$, receipt $4(1 - \tfrac14) = 3$.

**3.2.** For $0 \le p \le 1/2$: $\Pr(X_2 < p) = 0$, the item sells surely, receipt $p$.
For $1/2 < p \le 1$: $\Pr(X_1 < p) = p$, $\Pr(X_2 < p) = 1/2$, receipt $p(1 - p/2)$. Its
derivative $1 - p$ is positive on $(1/2,1)$, so this polynomial is strictly increasing up to
$p = 1$, where it equals $1/2$ and its slope is zero. The full receipt drops to zero for every
$p > 1$: only its left-hand slope at $1$ is zero. Both pieces reach
$1/2$, at $p = 1/2$ and $p = 1$, and the second piece's supremum on $(1/2,1]$ is $1/2$ at $p = 1$.
Best receipt $1/2$, attained at $p = 1/2$ and at $p = 1$.

**3.3, 3.4.** In §3.1 and §3.2.

**3.5.** $\mu_1 = \tfrac12\delta_1 + \tfrac12\delta_2$, $\mu_2 = \delta_0$, $p = 1$. Bidder 1 always
accepts, so the true receipt is $1$. The CDF formula uses $G_1(1) = \tfrac12$ and $G_2(1) = 1$ and
reports $1 \cdot (1 - \tfrac12) = \tfrac12$, exactly half. The missing half is the atom of $\mu_1$
at the price.

## Lean cross-references (ATLAS at `94ece870`)

- `S.postedPriceAlloc` and `S.postedPricePayment` (module `.../VirtualValuation.lean`) sell when
  the value *strictly exceeds* the price ($r < t$). They agree with the ties-buy rule of this course
  for laws without an atom at the price, which is the setting of
  `S.integral_postedPricePayment_mul_density` (continuous density on a compact interval). At an
  atom they do not: for $\delta_3$ and price 3 they record no sale. A course statement about laws
  with atoms needs its own receipt or a bridge lemma.
- Mathlib: `MeasureTheory.Measure.pi_pi` gives the box measure in the proof of Proposition 3.1;
  `ProbabilityTheory.cdf_eq_real` identifies the CDF with the measure of `Iic`, so the strict
  lower tail is the measure of `Iio` and differs from the CDF by the atom.

### Companion proofs

[Public proof snapshot](README.md#companion-link-status), 2026-12-06 (UTC):

- [AnonymousPostedPrice](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/AnonymousPostedPrice.lean) ([PR #19089](https://github.com/facebookresearch/atlas-lean/pull/19089), merged 2026-12-04 as `7d148ee7`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousSaleProbability_eq`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.expectedAnonymousRevenue_eq`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.expectedAnonymousRevenue_eq_cdf`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_anonymousReceipt_le_of_coupling`. A bid equal to the price accepts; refusal means a bid strictly below the price. The CDF form assumes no atom at the offered price.
