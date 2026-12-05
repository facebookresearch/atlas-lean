# Unit 8. A constructive constant-factor bound for anonymous pricing

[Course guide](README.md) · Previous: [Unit 7. The ex ante relaxation](unit-07-ex-ante-relaxation.md) · Next: [Unit 9. Hartline–Roughgarden: anonymous reserves and monopoly reserves](unit-09-hartline-roughgarden.md)

## Learning objectives

1. Prove $\mathrm{AP} \ge E/4$ for any feasible ex ante quantiles with total revenue $E > 0$, for
   independent regular (not necessarily identical) bidders, by an explicit price $E/2$.
2. Assemble $\mathrm{OPT} \le \mathrm{EAR} \le 4\,\mathrm{AP}$, with every step derived from the
   priors and IC, not assumed.
3. Handle the endpoints: quantiles $0$ and $1$, unbounded supports, and $E = 0$.
4. Contrast this constant with the sharp constants of Units 10 and 12.

## Prerequisites

- [Unit 3](unit-03-sale-events-atoms-and-coupling.md) (Proposition 3.1: AP receipt with strict lower tails), [Unit 5](unit-05-quantiles-and-revenue-curves.md) (quantile convention,
  Lemma 5.1 and the chord bound Lemma 5.2), [Unit 7](unit-07-ex-ante-relaxation.md) (Theorem 7.2: $\mathrm{OPT} \le \mathrm{EAR}$).

## Notes

### 8.1 The threshold-and-chord argument

Fix independent regular laws $\mu_i$ with raw revenue curves $P_i$, and quantiles $q_i \in (0,1]$
with $\sum_i q_i \le 1$. Let $v_i = v_i(q_i)$ be the value at quantile $q_i$, so
$P_i(q_i) = v_i q_i$ and $\mu_i([v_i,\infty)) \ge q_i$, and let $E = \sum_i v_i q_i > 0$.

**Theorem 8.1.** At the price $p = E/2$, $\mathrm{AP}(p) \ge E/4$.

*Proof.* Let $S = \{i : v_i \ge p\}$ and $L$ the rest.

*Low values.* $\sum_{i \in L} v_i q_i < p \sum_{i \in L} q_i \le p = E/2$ when $L \neq \emptyset$, so
$\sum_{i\in S} v_i q_i \ge E/2 > 0$, and $S \ne \emptyset$.

*High values accept often.* For $i \in S$ let $s_i = \mu_i([p,\infty))$. Since $p \le v_i$,
$s_i \ge \mu_i([v_i,\infty)) \ge q_i$. If $s_i = 1$ for some $i \in S$, the item sells surely at
$p$ and $\mathrm{AP}(p) = p = E/2$. Otherwise $q_i \le s_i < 1$, so $p > \ell_i$ (else $s_i = 1$) and $p \le v_i$
is at most the top of the support; by Lemma 5.1, $v_i(s_i) = p$ and $P_i(s_i) = p\,s_i$. The chord
bound (Lemma 5.2 on $[q_i, 1]$, with $P_i(1) = \ell_i \ge 0$) gives

$$p\,s_i = P_i(s_i) \ge v_i q_i\,\frac{1 - s_i}{1 - q_i} \ge v_i q_i\,(1 - s_i),
\quad\text{so}\quad \frac{s_i}{1 - s_i} \ge r_i := \frac{v_i q_i}{p}.$$

*Multiply failures.* $\sum_{i\in S} r_i \ge (E/2)/p = 1$. By independence and Proposition 3.1,

$$\Pr(\text{no sale at } p) \le \prod_{i\in S}(1 - s_i) \le \prod_{i\in S}\frac{1}{1 + r_i}
\le \frac{1}{1 + \sum_{i\in S} r_i} \le \frac12,$$

using $\prod(1 + r_i) \ge 1 + \sum r_i$ for $r_i \ge 0$. So $\mathrm{AP}(p) \ge p/2 = E/4$. $\square$

**Corollary 8.2.** For independent regular bidders with $0 < \mathrm{OPT} < \infty$,
$\mathrm{OPT} \le 4\,\mathrm{AP}$.

*Proof.* By Theorem 7.2, $\mathrm{OPT} \le \mathrm{EAR}$, so $\mathrm{EAR} > 0$; and for regular laws $\bar P_i = P_i$ on
$(0,1]$ (Proposition 5.0). The argument below shows $\mathrm{AP} \ge E/4$ for the value $E$ of every
feasible $q$. If $\mathrm{EAR} = \infty$, such values are unbounded, so $\mathrm{AP} = \infty$; this is impossible
because $\mathrm{AP} \le \mathrm{OPT} < \infty$ (AP is a feasible mechanism). Hence $\mathrm{EAR} < \infty$. Given
$0 < \varepsilon < \mathrm{EAR}$ choose feasible $q$ with
$\sum_i \bar P_i(q_i) \ge \mathrm{EAR} - \varepsilon$. A coordinate with $q_i = 0$ is the zero allocation and
contributes $\bar P_i(0) = 0$ (Unit 7, §7.1); let $I = \{i : q_i > 0\}$, so
$E = \sum_{i\in I} P_i(q_i) \ge \mathrm{EAR} - \varepsilon > 0$. Theorem 8.1 applied to the bidders in $I$ gives
a price $p = E/2 \ge 0$ at which those bidders alone buy with probability at least $1/2$. The other
bidders only add factors at most 1 to the no-sale product of Proposition 3.1, so
$\mathrm{AP} \ge \mathrm{AP}(p) \ge E/4 \ge (\mathrm{EAR} - \varepsilon)/4$. Let $\varepsilon \to 0$. $\square$

Regularity is used twice: through Lemma 5.1, so that the revenue $p\,s_i$ actually collected at $p$
equals $P_i(s_i)$, and in the chord bound (concavity of the raw curve on $[q_i,1]$). Without it the
bound fails in general (Unit 10, the irregular family; Unit 5, §5.6). EAR domination is a
theorem here (Unit 7), not a premise.

### 8.2 Comparison

The constant 4 is not sharp. Unit 10 replaces it by the exact supremum $\rho$ of $\mathrm{EAR}/\mathrm{AP}$,
and Unit 12 by the exact supremum $C^*$ of $\mathrm{OPT}/\mathrm{AP}$. HR's Theorem 5.1 obtains 4 for
$\mathrm{OPT}/\mathrm{AR}$ by a different route (Unit 9); Corollary 8.2 with Proposition 2.4 gives the
same constant for AR.

## Boundary examples

1. **Zero revenue.** All laws $\delta_0$: $\mathrm{OPT} = \mathrm{AP} = 0$; the ratio is excluded
   and $\mathrm{OPT} \le 4\,\mathrm{AP}$ holds as $0 \le 0$.
2. **Quantile 1.** If $q_i = 1$ and $i \in S$, bidder $i$'s lowest value is at least $p$ and the
   item sells surely at $p$.
3. **Unbounded support.** Equal-revenue bidders have $P(0^+) = 1$; EAR is a supremum (Unit 7, §7.4)
   and the proof uses quantiles $q_i > 0$ only.

## Problems

**8.1 (short).** For independent $\mathrm{TRI}(4, 1/4)$ and $\mathrm{TRI}(2, 1/2)$ with $q = (1/4, 1/2)$,
compute $E$, $p = E/2$, each $s_i$, the bound of Theorem 8.1, and the exact $\mathrm{AP}(p)$.

**8.2 (short).** Same for $\mathrm{TRI}(\sqrt2, 1/2)$ and $\mathrm{TRI}(1, 1/2)$ with $q = (1/2, 1/2)$:
the threshold $p$ is irrational.

**8.3 (proof).** Prove Theorem 8.1, including the cases $L = \emptyset$ and $s_i = 1$.

**8.4 (proof).** Prove Corollary 8.2, treating $q_i = 0$ and unbounded supports by limits.

**8.5 (higher level).** For the uniform law on $\{1, 2\}$ (irregular) and $q = 1/2$, show the chord
bound of Lemma 5.2 fails on $(1/2, 1)$. Does the conclusion of Theorem 8.1 still hold for this
one-bidder instance, and why does that not rescue the theorem for irregular laws?

## Worked solutions

The triangular law $\mathrm{TRI}(v, q)$ has $\mu([x,\infty)) = \dfrac{vq}{(1-q)x + vq}$ for $0 < x \le v$ and $0$ for $x > v$.

**8.1.** $E = 4\cdot\tfrac14 + 2\cdot\tfrac12 = 2$, $p = 1$, $S = \{1,2\}$. $s_1 = \tfrac{1}{3/4 + 1} = \tfrac47$,
$s_2 = \tfrac{1}{1/2 + 1} = \tfrac23$. Check: $s_1/(1-s_1) = 4/3 \ge r_1 = 1$, $s_2/(1-s_2) = 2 \ge r_2 = 1$.
$\Pr(\text{no sale}) = \tfrac37\cdot\tfrac13 = \tfrac17 \le \tfrac13 = 1/(1 + r_1 + r_2)$.
$\mathrm{AP}(1) = 1 - \tfrac17 = \tfrac67 \ge E/4 = \tfrac12$. (The best anonymous price on this
instance is $p = 2$, where $\mathrm{TRI}(2,1/2)$ accepts with probability $1/2$ by its atom and
$\mathrm{TRI}(4,1/4)$ with probability $2/5$: $\mathrm{AP}(2) = 2(1 - \tfrac35\cdot\tfrac12) = \tfrac75$.)

**8.2.** $E = (\sqrt2 + 1)/2$, $p = (\sqrt2+1)/4 \approx 0.6036$, both $v_i \ge p$.
$\Pr(\text{refuse}) = \dfrac{p/2}{p/2 + v_i/2}$, so
$\mathrm{AP}(p) = p\Big(1 - \dfrac{p}{p + \sqrt2}\cdot\dfrac{p}{p+1}\Big) = \dfrac{243 + 255\sqrt2}{1127} \approx 0.5356$,
and $E/4 \approx 0.3018$.

**8.3, 8.4.** In §8.1.

**8.5.** $P(q) = 2q$ on $(0, 1/2]$ and $P(q) = q$ on $(1/2, 1]$, so $P(1/2) = 1$ and $P(1) = 1$. The
chord from $(1/2, 1)$ to $(1, 1)$ is the constant 1, while $P(s) = s < 1$ on $(1/2, 1)$: the chord
bound fails. Here $E = 1$, $p = 1/2$ is below the lowest value, $s = 1$, and $\mathrm{AP}(1/2) = 1/2 \ge 1/4$
by the "sells surely" case, so the instance satisfies the conclusion without the chord step. For a
theorem over all irregular laws the chord step is needed, and Unit 10's family (values $H^i$ with
probability $H^{-i}$, else 0) has $\mathrm{EAR}/\mathrm{AP} \to n$.

## Lean cross-references (ATLAS at `94ece870`)

- `S.FiniteValuePrior.tailQuantile` uses the at-or-above convention of this unit.

### Companion proofs

The following links identify exact source revisions. Each item gives the status of its pull
request on 2026-12-05 ([link status](README.md#companion-link-status)); an open pull request is linked at a specific revision, not as evidence that its results have
landed. Read each theorem with its stated hypotheses.

- [ThresholdChordPricing](https://github.com/facebookresearch/atlas-lean/blob/87f164e6b4b98e92c137081b03a1dfaa76392d4b/MathlibExt/GameTheory/MechanismDesign/ThresholdChordPricing.lean) ([PR #19122](https://github.com/facebookresearch/atlas-lean/pull/19122), open on 2026-12-05; linked at the checked revision): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.quarter_exAnteObjective_le_anonymousPrice`. For a feasible quantile vector with objective E > 0, the common price E/2 sells with probability at least one half. E is the objective at that vector, not its supremum.
- [AnonymousPricingQuarter](https://github.com/facebookresearch/atlas-lean/blob/49e4bb137a6886e7ef3c6f89ec9172b772c281ba/MathlibExt/GameTheory/MechanismDesign/AnonymousPricingQuarter.lean) ([PR #19219](https://github.com/facebookresearch/atlas-lean/pull/19219), open on 2026-12-05; linked at the checked revision): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.quarter_exAnteRevenue_le_expectedAnonymousRevenue`. This covers the same inequality for the integral of the seller’s actual receipt.
- [AnonymousPricingOptimalBoundGeneral](https://github.com/facebookresearch/atlas-lean/blob/16bfa1df586ba1b9eb2c9ccffe5d82c4f53ae35c/MathlibExt/GameTheory/MechanismDesign/AnonymousPricingOptimalBoundGeneral.lean) ([PR #19281](https://github.com/facebookresearch/atlas-lean/pull/19281), open on 2026-12-05): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_of_slices`. This covers a four-approximation for actual revenue, assuming incentives and integrable payments at every nonnegative report.
- [AnonymousPricingOptimalBoundSupport](https://github.com/facebookresearch/atlas-lean/blob/d664a47c002cb6de9a34a683b58abce1e9566b78/MathlibExt/GameTheory/MechanismDesign/AnonymousPricingOptimalBoundSupport.lean) ([PR #19322](https://github.com/facebookresearch/atlas-lean/pull/19322), open on 2026-12-05): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_support_of_slices`. This covers the same four-approximation when each bidder’s interim rules are incentive compatible and individually rational only among the reports in a set that carries that bidder’s law, for example its support, with integrable payments and payment slices at those reports. Values are independent and regular on $[0,\infty)$. The constant 4 is this unit’s constructive constant, not a sharp one.
