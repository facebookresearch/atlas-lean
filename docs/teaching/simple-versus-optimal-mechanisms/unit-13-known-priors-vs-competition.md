# Unit 13. Known priors versus competition

[Course guide](README.md) · Previous: [Unit 12. The tight optimal-auction gap for anonymous pricing (JQ, Theorem 1)](unit-12-tight-optimal-auction-gap.md) · Next: [Unit 14. Uniform capstone](unit-14-uniform-capstone.md)

## Learning objectives

1. State the Bulow–Klemperer theorem (R, Lecture 6, Theorem 4.1): for i.i.d. regular values and
   $n \ge 1$, $\mathbb{E}[\mathrm{Vickrey}_{n+1}] \ge \mathbb{E}[\mathrm{OPT}_n]$; prove it for a regular law with a
   continuous positive density on a compact interval, including the rent the construction leaves to
   the added bidder.
2. Combine it into $\mathrm{AP}_n(F) \le \mathrm{OPT}_n(F) \le \mathrm{Vickrey}_{n+1}(F)$.
3. Keep the comparison in expectation: it is false profile by profile.
4. Explain the quantifier order of a known-prior benchmark, $\forall F\,\exists p$, and why a single
   distribution-blind price fails ($\exists p\,\forall F$ is false).

## Prerequisites

- [Unit 4](unit-04-order-statistics-and-competition-payments.md) (second-price revenue), [Unit 6](unit-06-ic-virtual-surplus-and-the-optimal-auction.md) (Theorem 6.1: revenue equals virtual surplus).

## Notes

### 13.1 The theorem

**Theorem 13.1 (Bulow–Klemperer, compact-density case).** Let $F$ be regular with a continuous
positive density on $[a,b]$, $0 \le a < b$, and $n \ge 1$. Then the expected revenue of the
second-price auction with no reserve and $n+1$ i.i.d. bidders from $F$ is at least the optimal expected
revenue with $n$ such bidders.

R (Lecture 6, Theorem 4.1) states the theorem for regular $F$; the roadmap page "Bulow–Klemperer theorem"
in `GameTheory/mechanism-design/single-parameter-auctions/` states it for regular laws with a density on
$[0, h]$. Theorem 13.1 is the case the course proves; laws with an atom or unbounded support (the
equal-revenue law) need the boundary term of Unit 6, §6.4.

*Proof.* Write $\mathrm{VS}(M) = \mathbb{E}[\sum_i \varphi(v_i)x_i(v)]$ for the expected virtual surplus of a
mechanism $M$ with allocation $x$, and $\varphi$ for the common nondecreasing virtual value.

1. *The second-price auction maximizes virtual surplus among rules that always allocate.* For any
   allocation with $\sum_i x_i(v) = 1$, $\sum_i \varphi(v_i)x_i(v) \le \max_i \varphi(v_i) = \varphi(\max_i v_i)$,
   which the second-price auction attains by serving a highest value.
2. *Its revenue equals its virtual surplus.* It is DSIC and ex post IR, and a bidder of the lowest value $a$
   wins only on a tie, an event of probability 0, so $U_i(a) = 0$; Theorem 6.1 gives
   $\mathrm{Rev}(\mathrm{SP}_{n+1}) = \mathrm{VS}(\mathrm{SP}_{n+1})$.
3. *The comparison mechanism.* Let $M$ run the optimal $n$-bidder auction (Theorem 6.2: zero utility at
   value $a$) on bidders $1,\dots,n$ and, when it does not sell, give the item to bidder $n+1$ for free.
   $M$ is DSIC for $n+1$ bidders and always allocates. Bidder $n+1$ never pays and receives the item with
   probability $\Pr(\text{unsold})$ whatever his value, so $U_{n+1}(a) = a\Pr(\text{unsold})$, while
   $U_i(a) = 0$ for $i \le n$. Theorem 6.1 gives
   $\mathrm{OPT}_n = \mathrm{Rev}(M) = \mathrm{VS}(M) - a\Pr(\text{unsold})$.
4. Combining, $\mathrm{Rev}(\mathrm{SP}_{n+1}) = \mathrm{VS}(\mathrm{SP}_{n+1}) \ge \mathrm{VS}(M) = \mathrm{OPT}_n + a\Pr(\text{unsold}) \ge \mathrm{OPT}_n$. $\square$

(Equivalently, by independence $\mathrm{VS}(M) = \mathrm{OPT}_n + \Pr(\text{unsold})\,\mathbb{E}[\varphi(v_{n+1})]$ and
$\mathbb{E}[\varphi(v)] = \int_a^b(vf - (1 - F)) = a$; the two computations of bidder $n+1$'s term agree.)

With $\mathrm{AP}_n \le \mathrm{OPT}_n$ (AP is a feasible mechanism):
$\mathrm{AP}_n(F) \le \mathrm{OPT}_n(F) \le \mathrm{Vickrey}_{n+1}(F)$.

### 13.2 In expectation only

Revenue here is an expectation over i.i.d. draws. On a single profile the $(n+1)$-bidder second-price
auction can earn less than $\mathrm{OPT}_n$'s mechanism: with $n = 1$, $U[0,1]$, the profile
$(v_1, v_2) = (0.9, 0.1)$ gives second price $0.1$ while the monopoly price $1/2$ collects $0.5$
from bidder 1.

### 13.3 Quantifiers

The known-prior benchmark $\mathrm{AP}(F) = \sup_p \mathrm{AP}(p, F)$ chooses $p$ after seeing $F$:
$\forall F\ \exists p$. A fixed price $p$ for all $F$ fails. With one bidder and point masses
$\delta_c$: at $c < p$ the price earns 0 while $\mathrm{AP}(\delta_c) = c > 0$; at $c = Kp$ it earns $p$,
a $1/K$ fraction. Rescaling the same shape of prior moves the optimal price, and the ratio of a fixed
price to the optimum can be 0 or arbitrarily small. The second-price auction is prior-independent and
still competitive, which is the content of Theorem 13.1.

## Problems

**13.1 (short).** $n = 1$, $F = U[0,1]$: compute the monopoly revenue and the two-bidder second-price
revenue.

**13.2 (short).** For $F = U[0,b]$ and $n = 2$, compute $\mathrm{OPT}_2$ and $\mathrm{Vickrey}_3$.

**13.3 (proof).** Prove Theorem 13.1, and show that the two expressions for bidder $n+1$'s term,
$U_{n+1}(a) = a\Pr(\text{unsold})$ and $\Pr(\text{unsold})\,\mathbb{E}[\varphi(v_{n+1})]$, agree.

**13.4 (proof).** Prove that no single price $p > 0$ satisfies $\mathrm{AP}(p, \delta_c) \ge \tfrac12\mathrm{AP}(\delta_c)$
for all $c > 0$.

**13.5 (higher level).** Show the regularity hypothesis is used: give an i.i.d. irregular $F$ and $n$ with
$\mathrm{Vickrey}_{n+1}(F) < \mathrm{OPT}_n(F)$.

## Worked solutions

**13.1.** Monopoly price $1/2$, revenue $1/4$. Two-bidder second price: $\mathbb{E}[\min] = 1/3 > 1/4$.

**13.2.** $\mathrm{OPT}_2 = \tfrac5{12}b$ (Unit 14 scaled by $b$). $\mathrm{Vickrey}_3 = b\cdot\tfrac{3-1}{3+1} = \tfrac b2 > \tfrac5{12}b$.

**13.3.** In §13.1. For the second claim, $\mathbb{E}[\varphi(v)] = \int_a^b (vf - (1 - F)) = \mathbb{E}[v] - (\mathbb{E}[v] - a) = a$,
using $\int_a^b (1 - F) = \mathbb{E}[v] - a$; and $\Pr(\text{unsold})$ does not depend on $v_{n+1}$.

**13.4.** At $c < p$ the price earns 0. So $p$ must be at most every $c > 0$, impossible for $p > 0$.

**13.5.** $n = 1$ and $F$ putting mass $1/H$ on $H > 1$ and $1 - 1/H$ on $0$ (a gap in the support,
so irregular). $\mathrm{OPT}_1 = H\cdot\tfrac1H = 1$ (post $H$). With two bidders the second price is $H$
only when both values are $H$: $\mathrm{Vickrey}_2 = H\cdot H^{-2} = 1/H < 1 = \mathrm{OPT}_1$.

## Lean cross-references (ATLAS at `94ece870`)

- The roadmap page "Bulow–Klemperer theorem" (`GameTheory/mechanism-design/single-parameter-auctions/`)
  states the theorem for regular laws with a density on $[0,h]$; Theorem 13.1 is its compact-density
  case with lower end $a \ge 0$.
- Inputs: `MD.QuasilinearMechanism.vickrey`, root `vickreyPrice`, `S.integral_sum_payment_eq`,
  `ProbabilityTheory.hasLaw_orderStatistic_betaMeasure` (uniform case of Problem 13.2).

### Companion proofs

[Public proof snapshot](README.md#companion-link-status), 2026-12-06 (UTC):

- [AnonymousPostedPrice](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/AnonymousPostedPrice.lean) ([PR #19089](https://github.com/facebookresearch/atlas-lean/pull/19089), merged 2026-12-04 as `7d148ee7`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.expectedAnonymousRevenue_eq`. The product formula gives expected revenue at a fixed price. Choosing the best such price uses the buyers’ laws; a sample-based rule below does not.
- [SingleSamplePricing](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/SingleSamplePricing.lean) ([PR #19278](https://github.com/facebookresearch/atlas-lean/pull/19278), merged 2026-12-05 as `fa11ded7`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.half_sSup_le_singleSampleRevenue`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.not_exists_fixedPrice_half`. This covers one sampled price versus the best fixed price; a distribution-blind fixed price does not give the same guarantee.
- [BulowKlempererRaw](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/BulowKlempererRaw.lean) ([PR #19445](https://github.com/facebookresearch/atlas-lean/pull/19445), merged 2026-12-06 as `21bf6332`): `MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.IsRawAdmissible`, `MathlibExt.GameTheory.MechanismDesign.BulowKlemperer.raw_bulowKlemperer`. Beyond the compact-density case of Theorem 13.1, one extra i.i.d. bidder bounds the expected total payment of every mechanism in the stated class for a nonnegative raw-regular law. The class requires feasible measurable allocations, integrable payments and every nonnegative-report payment slice integrable, Bayesian truthfulness for almost every true type against every nonnegative report, and interim individual rationality almost everywhere. The comparison is in expectation, can be equality, and does not require a density or a finite marginal mean.
