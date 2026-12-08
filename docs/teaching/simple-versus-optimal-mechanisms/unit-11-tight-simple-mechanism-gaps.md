# Unit 11. Tight gaps among simple mechanisms (J, Theorems 1–3)

[Course guide](README.md) · Previous: [Unit 10. The sharp ex ante bound](unit-10-sharp-ex-ante-bound.md) · Next: [Unit 12. The tight optimal-auction gap for anonymous pricing (JQ, Theorem 1)](unit-12-tight-optimal-auction-gap.md)

## Learning objectives

1. State J's Theorems 1–3 with their exact distribution classes and constants.
2. Prove the upper bound $\mathrm{AR}/\mathrm{AP} \le \pi^2/6$ in the asymmetric general setting,
   including the tail integral and the series evaluation.
3. Describe the matching lower-bound families, finite and approaching the supremum, and why the
   i.i.d. regular case does not give tightness.
4. Present the OPT vs AR instances of Theorem 3 with bounded numerical certificates that the ratio
   exceeds 2, without claiming exact decimal values.
5. Contrast a product of worst-case factors with a factor attained jointly on one instance.

## Prerequisites

- [Unit 4](unit-04-order-statistics-and-competition-payments.md) (Proposition 4.1 and J's Lemma 7), [Unit 5](unit-05-quantiles-and-revenue-curves.md) (triangular laws), [Unit 10](unit-10-sharp-ex-ante-bound.md) (the program method).

## Notes

### 11.1 Statements

Let $C^* = 2 + \int_1^\infty (1 - e^{-Q(x)})\,dx$ with $Q(x) = -\ln(1 - x^{-2}) - \tfrac12\sum_{k\ge1}k^{-2}x^{-2k}$.

- **Theorem 11.1 (J, Theorem 1).** Independent regular values: $\sup \mathrm{SPM}/\mathrm{AP} = C^*$.
- **Theorem 11.2 (J, Theorem 2).** $\sup \mathrm{AR}/\mathrm{AP} = \pi^2/6$, in each of the asymmetric
  general, asymmetric regular, and i.i.d. general settings.
- **Theorem 11.3 (J, Theorem 3).** There are a three-bidder and a four-bidder instance, independent
  and regular, with $\mathrm{OPT}/\mathrm{AR}$ equal to $2.1361$ and $2.1596$ (rounded).

In the i.i.d. regular setting AR is the optimal auction (Myerson: common virtual value, common
reserve), so $\mathrm{AR}/\mathrm{AP} = \mathrm{OPT}/\mathrm{AP} \le e/(e-1) < \pi^2/6$. A's journal introduction and its
Figure 1 attribute the bound $e/(e-1)$ to Chawla et al. (2010a) and Yan (2011) and its tightness to
Dütting et al. (2016); J's Table 2 lists $e/(e-1)$ for i.i.d. regular OPT vs AP. The tight instances for
Theorem 11.2 are therefore asymmetric regular or i.i.d. irregular.

### 11.2 Theorem 11.1 in outline

Upper bound (J §§3.1–3.2): an optimal SPM for a regular instance uses prices $p_i^*$; replacing each
$\mu_i$ by $\mathrm{TRI}(p_i^*, \mu_i([p_i^*,\infty)))$ keeps that SPM's revenue and lowers every AP
receipt (Lemma 2). For triangular instances sorted by $v_i$, the optimal SPM posts $v_i$ in that
order and earns $\sum_i v_iq_i\prod_{j<i}(1 - q_j)$ (Lemma 1). Two special laws, $\mathrm{TRI}(\infty)$
and the point mass at 1, each contribute 1 (the "2" in $C^*$); the remaining small bidders are
replaced by a continuum whose winning virtual value has CDF $e^{-Q(x)}$ on $[1,\infty)$ (Lemma 4).
Lower bound (§3.3): Example 1 discretizes $[a,b]$ with $a$, $b$ depending on $\varepsilon$ and gives
$\mathrm{SPM} \ge C^* - 6\varepsilon$ for large $n$ (Lemma 6), with $\mathrm{AP} \le 1$.
(J's text closes Lemma 6 with "the lower-bound part ... of Theorem 2 are settled"; the lemma is the
lower bound of Theorem 1.)

### 11.3 Theorem 11.2: the upper bound in full

Let $D_1, D_2$ be the CDFs of the highest and second-highest values (Unit 4). Normalize $\mathrm{AP} = 1$.

1. $p(1 - D_1(p^-)) \le 1$ for all $p$ gives $D_1 \ge \Psi_1 := (1 - 1/p)^+$ (at continuity points, and
   by right limits everywhere).
2. $D_2 = D_1\big(1 + \sum_i(1/F_i - 1)\big) \ge D_1\big(1 + \sum_i \ln(1/F_i)\big) = D_1(1 - \ln D_1)$,
   using $x - 1 \ge \ln x$. (If some $F_i(p) = 0$, then $D_1(p) = 0$, the constraint $D_1 \ge \Psi_1$
   forces $p \le 1$, and there $\Psi_2(p) = 0 \le D_2(p)$; so the bound below holds trivially.) The map $d(x) = x(1 - \ln x)$ is increasing on $(0,1]$ with $d(0^+) = 0$,
   so $D_2 \ge \Psi_2 := d(\Psi_1)$, i.e. $\Psi_2 = 0$ on $[0,1]$ and $(1 - 1/p)(1 - \ln(1 - 1/p))$ on $(1,\infty)$.
3. By Proposition 4.1, $\mathrm{AR}(p) \le p(1 - \Psi_1(p)) + \int_p^\infty(1 - \Psi_2)$. For $p \le 1$
   this is $p + (1 - p) + \int_1^\infty(1-\Psi_2) $; for $p > 1$ it is $1 + \int_p^\infty(1-\Psi_2)$,
   smaller. So $\mathrm{AR} \le 1 + \int_1^\infty (1 - \Psi_2(x))\,dx$.
4. With $w = 1/x$: $1 - \Psi_2 = w + (1 - w)\ln(1 - w) = \sum_{k\ge1}\frac{w^{k+1}}{k(k+1)}$ (expand
   $\ln(1-w)$ and collect). Tonelli and $\int_1^\infty x^{-(k+1)}\,dx = 1/k$ give
   $\int_1^\infty(1 - \Psi_2) = \sum_{k\ge1}\frac{1}{k^2(k+1)} = \sum_k\big(\tfrac1{k^2} - \tfrac1{k(k+1)}\big) = \tfrac{\pi^2}{6} - 1$.

So $\mathrm{AR}/\mathrm{AP} \le \pi^2/6$, with no regularity used.

Lower bounds: Example 2 (i.i.d., irregular): $F_n(p) = (1 - 1/p)^{1/n}$ on $(1,\infty)$, 0 below;
$\mathrm{AP}(p) = 1$ for every $p > 1$ and $\mathrm{AR}(1) \to \pi^2/6$. Example 3 (asymmetric regular,
triangular, $2n$ bidders) has $\mathrm{AR}(1+\varepsilon) \ge \pi^2/6 - 3\varepsilon$ (Lemma 8).

### 11.4 Theorem 11.3: the instances and what is certified

Three bidders: $\mathrm{TRI}(\infty)$ (CDF $x/(x+1)$), $\mathrm{TRI}(v_1, 1/v_1^2)$ with $v_1 > 1$, and a
point mass at $v_2$, the root of
$v_2 + \frac{v_1}{1 + v_1 - v_1^2}\ln\Big(\frac{1 + v_1}{1 + v_2}\cdot\frac{v_2(v_1^2 - 1) + v_1}{v_1^3}\Big) = 1$.
J show $\mathrm{AR}(v_1) = \mathrm{AR}(v_2) = 1$ and, by their Lemma 9 (on triangular instances AR is
maximized at a monopoly price), $\mathrm{AR} = 1$, while posting prices in decreasing order gives
$1 + 1/v_1 + v_2(1 - 1/v_1^2)$. At $v_1 = 1.5699$: $v_2 = 0.83987$, ratio $2.13608$.

Two cautions, both handled in the course:

- **$\mathrm{TRI}(\infty)$ makes "OPT" a supremum.** Its virtual value is $-1$ everywhere (Unit 6, §6.4),
  so the virtual-surplus rule never serves it; the term 1 is approached by posting a price $N \to \infty$
  to it first. Replacing $\mathrm{TRI}(\infty)$ by $\mathrm{TRI}(N, 1/N)$ gives a genuine finite triangular
  instance where SPM is a feasible mechanism, so $\mathrm{OPT} \ge \mathrm{SPM}$. Numerically:
  $N = 10^3$: SPM $= 2.13494$, max AR $\approx 1.00022$, ratio $\approx 2.1345$;
  $N = 10^6$: SPM $= 2.136076$, max AR $\approx 1.0000002$, ratio $\approx 2.13608$.
- **Strict claims need certificates, not decimals.** "$\mathrm{OPT}/\mathrm{AR} > 2$" is what the
  instance establishes; the margin above 2 is about $0.13$, far larger than any rounding. With
  the four-bidder parameters as printed (rounded to four digits), $\mathrm{AR}$ at the third monopoly
  price evaluates to $1.0000063$, slightly above 1, and the ratio to $2.15959$; the printed
  $2.1596$ is a rounded value of a nearby exact instance, not a constant to use in an inequality.

The maximum of AR over all reserves in these certificates uses J's Lemma 9 together with direct
evaluation on a grid; a certificate free of Lemma 9 would bound $\mathrm{AR}(r)$ between grid points
by monotonicity of its two terms.

### 11.5 Products of worst cases

$\mathrm{OPT}/\mathrm{AP} = (\mathrm{OPT}/\mathrm{AR})(\mathrm{AR}/\mathrm{AP})$ on each instance, so
$\sup\mathrm{OPT}/\mathrm{AP} \le \sup\mathrm{OPT}/\mathrm{AR}\cdot\sup\mathrm{AR}/\mathrm{AP}$. With
$C^*$ and $\pi^2/6$ this only gives $\sup\mathrm{OPT}/\mathrm{AR} \ge C^*/(\pi^2/6) \approx 1.593$,
weaker than the bound 2 from Unit 9. The two worst cases cannot be approached on the same instances:
if $\mathrm{OPT}/\mathrm{AR}$ were near $2.13$ and $\mathrm{AR}/\mathrm{AP}$ near $\pi^2/6$ together, then
$\mathrm{OPT}/\mathrm{AP}$ would be near $3.5 > C^*$, contradicting Theorem 12.1. On the Unit 9 family,
for example, $\mathrm{OPT}/\mathrm{AR} \to 2$ while $\mathrm{AR}/\mathrm{AP} = 1$.

## Problems

**11.1 (short).** Evaluate $1 + \int_1^\infty(1 - \Psi_2)$ by the series in §11.3, justifying the interchange.

**11.2 (short).** For Example 2 with $n = 2$, compute $\mathrm{AR}(1)$ in closed form.

**11.3 (proof).** Prove steps 1–3 of §11.3, including the use of left limits in step 1.

**11.4 (proof).** For the three-bidder instance, verify $\mathrm{AR}(v_1) = 1$ and
$\mathrm{AR}(p) = p/(p+1)$ for $p > v_1$.

**11.5 (higher level).** Show that the fixed-reserve AR revenue on Example 2 is the same for every
reserve in $[0,1]$, and decreasing in the reserve above 1.

## Worked solutions

**11.1.** Terms are nonnegative, so Tonelli allows summing under the integral:
$\sum_k \frac{1}{k(k+1)}\int_1^\infty x^{-(k+1)}dx = \sum_k \frac1{k^2(k+1)} = \frac{\pi^2}{6} - 1$; add 1.

**11.2.** $D_2 = 2F - F^2$ with $F = \sqrt{1 - 1/x}$, so $1 - D_2 = (1 - F)^2$. With $u = 1 - 1/x$,
$\int_1^\infty (1-\sqrt u)^2\,dx = \int_0^1 \frac{(1 - \sqrt u)^2}{(1-u)^2}du = \int_0^1\frac{du}{(1+\sqrt u)^2}
= \int_0^1 \frac{2s\,ds}{(1+s)^2} = 2\ln2 - 1$. $\mathrm{AR}(1) = 2\ln 2 \approx 1.3863$, J's table value.

**11.3.** In §11.3. Step 1 at a price $p$ where some law has an atom: $\mathrm{AP}(p) = p(1 - D_1(p^-))$,
so the constraint bounds $D_1(p^-)$; since $D_1(p) \ge D_1(p^-)$, $D_1 \ge \Psi_1$ everywhere.

**11.4.** For $p > v_1$ only bidder 0 can be at least $p$: $\mathrm{AR}(p) = p\Pr(v_0 \ge p) = p/(p+1)$.
At $p = v_1$: $Y_{(2)} \le v_1$ since bidders 1 and 2 never exceed $v_1$, and $Y_{(2)} > t \ge v_1$
is impossible, so $\mathrm{AR}(v_1) = v_1(1 - \tfrac{v_1}{v_1+1}\cdot\Pr(v_{1} < v_1)\cdot1)$ with
$\Pr(\mathrm{TRI}(v_1,q_1) < v_1) = 1 - q_1 = 1 - 1/v_1^2$:
$v_1\big(1 - \frac{v_1}{v_1+1}(1 - v_1^{-2})\big) = v_1\big(1 - \frac{v_1 - 1}{v_1}\big) = 1$.

**11.5.** All values exceed 1 almost surely, so for $r \le 1$:
$\mathrm{AR}(r) = r + (1 - r) + \int_1^\infty \Pr(Y_{(2)} > t)dt$, independent of $r$. For $r > 1$,
$\mathrm{AR}(r) = 1 + \int_r^\infty\Pr(Y_{(2)} > t)dt$, decreasing.

## Lean cross-references (ATLAS at `94ece870`)

- `ProbabilityTheory.hasLaw_orderStatistic_betaMeasure` gives the laws of i.i.d. uniform order
  statistics, the special case of $D_1$ and $D_2$ for uniform bidders.
- Root `vickreyPrice` is the second-highest value used in J's Lemma 7 (Unit 4, §4.2).

### Companion proofs

[Public proof snapshot](README.md#companion-link-status), 2026-12-06 (UTC):

- [SequentialPostedPriceRevenue](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/SequentialPostedPriceRevenue.lean) ([PR #19192](https://github.com/facebookresearch/atlas-lean/pull/19192), merged 2026-12-05 as `74f4c0eb`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousPricingBenchmark`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceBenchmark`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousPricingBenchmark_le_sequentialPostedPriceBenchmark`. This covers extended suprema and the direction of the constant-offer inclusion, not yet a sharp gap.
- [AnonymousReserveRevenue](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/AnonymousReserveRevenue.lean) ([PR #19319](https://github.com/facebookresearch/atlas-lean/pull/19319), merged 2026-12-05 as `0610bd7e`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveBenchmark_le`. This covers the upper bound $\mathrm{AR} \le (\pi^2/6)\,\mathrm{AP}$ for finitely many bidders with independent values of arbitrary real laws. Both benchmarks are suprema in the extended nonnegative reals over reserves and prices $\ge 0$, so infinite AP is covered.
- [AnonymousReserveIid](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/AnonymousReserveIid.lean) ([PR #19320](https://github.com/facebookresearch/atlas-lean/pull/19320), merged 2026-12-05 as `71823421`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sSup_iidRatios`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sSup_generalRatios`. Over admissible environments (at least one bidder, independent nonnegative values, $0 < \mathrm{AP} < \infty$), the supremum of AR/AP is $\pi^2/6$, both for i.i.d. values and for the asymmetric general class. The lower bound comes from J’s i.i.d. family, whose ratios approach the supremum.
- [AnonymousReserveRegular](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/AnonymousReserveRegular.lean) ([PR #19321](https://github.com/facebookresearch/atlas-lean/pull/19321), merged 2026-12-05 as `d7d3f6fb`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sSup_regularRatios`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.not_isRegular_witnessLaw_one`. This covers the same supremum $\pi^2/6$ over admissible environments of independent regular values (concave raw revenue curves), with finite triangular grid instances for the lower bound. The second theorem shows that the two-bidder member of the i.i.d. family of the previous item is not regular, so that family does not lie wholly in the regular class; the regular lower bound uses the grid instances instead.
- [JinThreeReserve](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/SingleItemLowerBounds/JinThreeReserve.lean) ([PR #19429](https://github.com/facebookresearch/atlas-lean/pull/19429), merged 2026-12-06 as `8a9bfbac`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinThree_reserveRevenue_candidates`. For the three specified independent buyers, the two candidate reserves $1.5699$ and $v_2$ each earn exactly one in expectation. A tie at the reserve is a sale. This equality does not say that these reserves maximize revenue.
