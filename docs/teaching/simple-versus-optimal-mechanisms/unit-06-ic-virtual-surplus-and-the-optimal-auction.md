# Unit 6. Incentive compatibility, virtual surplus and the optimal auction

[Course guide](README.md) · Previous: [Unit 5. Quantiles and revenue curves](unit-05-quantiles-and-revenue-curves.md) · Next: [Unit 7. The ex ante relaxation](unit-07-ex-ante-relaxation.md)

## Learning objectives

1. State and use Myerson's characterization of single-parameter BIC rules: monotone interim
   allocation and the payment identity, keeping the lowest type's utility as a free term.
2. Derive expected revenue = expected virtual surplus $-$ lowest-type utilities for independent
   bidders with compact supports and positive continuous densities.
3. Bound revenue by $\mathbb{E}[\max(0, \max_i \varphi_i(v_i))]$ using ex post feasibility and
   interim IR, and show the bound is attained in the regular case by the virtual-surplus maximizer
   with a monotone tie rule.
4. Explain why the identity needs a separate bridge for atoms and unbounded supports, using
   $\mathrm{TRI}(\infty)$, whose virtual value is $-1$ everywhere.

## Prerequisites

- [Unit 1](unit-01-bayesian-environment-and-incentives.md) (interim rules), [Unit 5](unit-05-quantiles-and-revenue-curves.md) (virtual values, regularity).
- `S.IsIncentiveCompatibleOn`, `S.IsIncentiveCompatibleOn.allocation_monotoneOn`,
  `S.IsIncentiveCompatibleOn.envelope_formula`, `S.IsIncentiveCompatibleOn.payment_formula`,
  `S.integral_sum_payment_eq`, `MD.monotone_allocation_of_monotone_virtualValue`,
  `S.integral_payment_mul_density_le_postedPrice`.

## Notes

### 6.1 One agent's interim rule

Let $(Q, T)$ be BIC on $[a,b]$ with $Q \in [0,1]$ and $U(t) = tQ(t) - T(t)$. Then (M §4, (4.6))
$U(s) + (t-s)Q(s) \le U(t)$, hence $Q$ is nondecreasing, $U$ is convex with $U' = Q$ a.e., and

$$T(t) = tQ(t) - U(a) - \int_a^t Q(s)\,ds. \tag{6.1}$$

Conversely, a nondecreasing $Q$ with $T$ given by (6.1) is BIC. Interim IR on $[a,b]$ is equivalent
to $U(a) \ge 0$, since $U$ is nondecreasing.

### 6.2 Revenue as virtual surplus

**Theorem 6.1 (M (4.12)).** Let bidder $i$'s value have a continuous density $f_i > 0$ on
$[a_i, b_i]$, independently, and let $(x, t)$ be a mechanism with measurable allocations in
$[0,1]$, integrable payments and integrable fixed-report slices, whose interim rules are BIC on
each $[a_i,b_i]$. Then

$$\mathbb{E}\Big[\sum_i t_i(v)\Big] = \mathbb{E}\Big[\sum_i \varphi_i(v_i)\,x_i(v)\Big] - \sum_i U_i(a_i).$$

*Proof sketch.* Integrate (6.1) against $f_i$ and exchange the order in the double integral:
$\int_a^b \int_a^t Q(s)\,ds\, f(t)\,dt = \int_a^b Q(s)(1 - F(s))\,ds$. So
$\mathbb{E}[T_i] = \int (t f(t) - (1 - F(t))) Q(t)\,dt - U(a) = \int \varphi(t) Q(t) f(t)\,dt - U(a)$.
Sum over $i$ and replace $Q_i$ by its definition as an integral over the others (Fubini). $\square$

### 6.3 The upper bound and its attainment

Ex post feasibility gives, pointwise, $\sum_i \varphi_i(v_i)x_i(v) \le \max(0, \max_i \varphi_i(v_i))$
because $x_i \ge 0$ and $\sum_i x_i \le 1$. Interim IR gives $U_i(a_i) \ge 0$. Hence for every
mechanism in Theorem 6.1 that is interim IR,

$$\text{Revenue} \le \mathbb{E}\big[\max(0, \max_i \varphi_i(v_i))\big]. \tag{6.2}$$

**Theorem 6.2 (M §6, regular case).** If each $\varphi_i$ is nondecreasing, the rule that gives
the item to a bidder with the largest nonnegative virtual value, with ties broken by a rule that
depends only on the vector of virtual values, together with threshold payments, is DSIC, ex post
IR, has $U_i(a_i) = 0$, and attains (6.2).

*Proof.* Fix others. As a function of $v_i$, bidder $i$'s allocation is
$\mathbf{1}[\varphi_i(v_i) \text{ wins}]$, which is nondecreasing because $\varphi_i$ is
nondecreasing and the tie rule sees only virtual values
(`MD.monotone_allocation_of_monotone_virtualValue`). Threshold payments (charge the infimum
winning bid) make a monotone deterministic rule DSIC and ex post IR with zero utility at the
bottom. The rule maximizes $\sum_i \varphi_i x_i$ pointwise, so Theorem 6.1 gives equality in (6.2). $\square$

A tie rule allowed to look at raw bids can break monotonicity on a flat piece of $\varphi$:
`MD.exists_decreasing_allocation_of_flat_virtualValue` is an explicit one-bidder instance.

### 6.4 Where the identity stops: atoms and unbounded support

$\mathrm{TRI}(\infty)$ has CDF $G(x) = x/(x+1)$ and density $(x+1)^{-2}$ on $[0,\infty)$, so
$\varphi(x) = x - \frac{1/(x+1)}{(x+1)^{-2}} = -1$. The virtual-surplus maximizer never serves this
bidder. Yet posting price $H$ earns $H/(H+1) \to 1$. The two facts are reconciled by the boundary
term that Theorem 6.1's compact support hides: for a posted price $H$ on $[0,\infty)$,

$$\int_H^\infty \varphi g = \int_H^\infty (x g(x) - (1 - G(x)))\,dx = H(1-G(H)) - \lim_{x\to\infty} x(1 - G(x)),$$

so revenue equals virtual surplus plus $\lim_{x\to\infty} x(1 - G(x)) = \lim_{q\to0^+}P(q)$. For
$\mathrm{TRI}(\infty)$ that limit is 1. An optimal-auction statement for unbounded laws, or for
laws with atoms such as $\mathrm{TRI}(v,q)$, needs this term and a separate limiting argument; the
compact-density theorem does not cover them.

## Boundary examples

1. **Lowest-type rent.** One bidder, $U[0,1]$, post price $1/2$ and give everyone a subsidy $c > 0$:
   BIC, interim IR, revenue $1/4 - c$, virtual surplus $1/4$; the identity holds with $U(0) = c$.
2. **Uniform virtual value** $\varphi(v) = 2v - 1$ on $[0,1]$.
3. **Flat virtual value**: tie rules on raw bids (above).
4. **$\mathrm{TRI}(\infty)$**: §6.4.

## Problems

**6.1 (short).** Compute $\varphi$ for $U[0,1]$ and for $U[0,b]$, and the optimal single-bidder price.

**6.2 (short).** Verify Theorem 6.1 for Boundary example 1 with $c = 1/10$.

**6.3 (proof).** Derive (6.2) from Theorem 6.1 and show where feasibility and interim IR enter.

**6.4 (proof).** Two i.i.d. $U[0,1]$ bidders: compute $\mathbb{E}[\max(0, 2\max(v_1,v_2) - 1)]$
and show that the second-price auction with reserve $1/2$ attains it.

**6.5 (higher level).** Show that for $\mathrm{TRI}(\infty)$ alone, $\sup_H H\Pr(v \ge H) = 1$ is not
attained by any posted price, that every IC and IR single-agent mechanism earns strictly less than
1, and that the supremum over mechanisms is still 1.

## Worked solutions

**6.1.** $\varphi(v) = v - (1 - v)/1 = 2v - 1$ on $[0,1]$, zero at $1/2$; price $1/2$, revenue $1/4$.
On $[0,b]$: $\varphi(v) = v - (1 - v/b)/(1/b) = 2v - b$, price $b/2$, revenue $b/4$.

**6.2.** Revenue $\int_{1/2}^1 \tfrac12\,dv - c = \tfrac14 - c$. Virtual surplus
$\int_{1/2}^1 (2v-1)\,dv = \tfrac14$. $U(0) = c$. Identity: $\tfrac14 - c = \tfrac14 - c$.

**6.3.** In §6.3.

**6.4.** With $m = \max(v_1,v_2)$, density $2m$ on $[0,1]$:
$\int_{1/2}^1 (2m - 1)\,2m\,dm = [\tfrac43 m^3 - m^2]_{1/2}^1 = \tfrac13 - (\tfrac16 - \tfrac14) = \tfrac5{12}$.
The second-price auction with reserve $1/2$ allocates to the highest bidder iff $m \ge 1/2$, which
for identical increasing $\varphi$ is the virtual-surplus maximizer; by Theorem 6.1 with $U = 0$ its
revenue is $5/12$. Unit 14 recomputes it from receipts.

**6.5.** $H\Pr(v \ge H) = H/(H+1) < 1$ for every finite $H$, and tends to 1. The price points are
$(\tfrac{1}{H+1}, \tfrac{H}{H+1})$, so the price-lottery curve is $\bar P(q) = 1 - q$ on $(0,1]$ and
$\bar P(0) = 0$. By Unit 7, Lemma 7.1, a single-agent IC, IR mechanism with sale probability $q$ earns at
most $\bar P(q) < 1$. So the supremum over mechanisms is 1 and is not attained.

## Lean cross-references (ATLAS at `94ece870`)

- `S.IsIncentiveCompatibleOn`, `S.isIncentiveCompatibleOn_iff_utility` (M (4.6)),
  `S.IsIncentiveCompatibleOn.allocation_monotoneOn`, `S.IsIncentiveCompatibleOn.envelope_formula`,
  `S.isIncentiveCompatibleOn_iff`, `S.IsIncentiveCompatibleOn.payment_formula`,
  `S.IsIncentiveCompatibleOn.utility_nonneg_of_lowest`, `S.isIncentiveCompatibleOn_and_utility_nonneg_iff`
  (module `.../SingleParameter.lean`).
- `S.integral_sum_payment_eq` (module `.../VirtualWelfare.lean`): Theorem 6.1 with exactly these
  hypotheses (finite index type, $a_i < b_i$, continuous positive densities normalized on
  $[a_i,b_i]$, measurable $[0,1]$-valued allocations, integrable payments and slices, BIC interim
  rules); the subtracted term is $\sum_i$ `truthfulUtility` at $a_i$. Also
  `S.integral_sum_payment_eq_of_truthfulUtility_eq`.
- `S.integral_payment_mul_density_le` and `S.integral_payment_mul_density_le_postedPrice` (module
  `.../VirtualValuation.lean`): the one-bidder case of (6.2) and Theorem 6.2 on a compact interval
  with continuous positive density; the posted price there sells on $r < t$.
- `MD.monotone_allocation_of_monotone_virtualValue`, `MD.monotone_allocation_of_strictMono_virtualValue`,
  `MD.allocation_le_of_virtualScore_lt`, `MD.exists_decreasing_allocation_of_flat_virtualValue`
  (module `.../VirtualSurplus.lean`).
- `MD.myersonPayment_eq_sum_of_step`, `MD.myersonPayment_eq_sum_of_step_of_forall` (module
  `.../MyersonPaymentStep.lean`): threshold payments of step allocations.
- The nearest graph node to the $n$-bidder attainment statement is the roadmap node "Optimal
  auctions for regular distributions" in
  `GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/`. Its scope is narrower
  than Theorem 6.2: values with continuous positive densities on bounded intervals, and optimality
  among dominant-strategy incentive-compatible, individually rational mechanisms, not among all
  BIC, interim IR mechanisms.

### Companion proofs

[Public proof snapshot](README.md#companion-link-status), 2026-12-06 (UTC):

- [UniformTwoOptimalRevenue](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/UniformTwoOptimalRevenue.lean) ([PR #19092](https://github.com/facebookresearch/atlas-lean/pull/19092), merged 2026-12-04 as `767a6c1a`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.virtualValue_unitUniform`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_revenue_le`. This covers the unit-uniform virtual value and a bound over all admissible two-bidder rules.
- [VirtualSurplusBound](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/VirtualSurplusBound.lean) ([PR #19455](https://github.com/facebookresearch/atlas-lean/pull/19455), merged 2026-12-06 as `1693740f`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_virtualCDF_of_slices`. For independent nonnegative raw-regular laws, expected payments are bounded by the sum of the limiting revenues at quantile zero plus the integral of the positive virtual maximum. The allocation is measurable and feasible; payments and their nonnegative-report slices are integrable. For almost every true type, truthful utility is nonnegative and dominates **every** nonnegative report. This is a bound for each such mechanism, not an attainment theorem.

**Additional worked material, checked on 2026-12-06 (UTC) at `main` [`b2c84c03`](https://github.com/facebookresearch/atlas-lean/commit/b2c84c034f2143cee7285ab95bb7097912ed5069).**
These are additional sources, not part of the [original companion snapshot](README.md#companion-link-status).

- [VirtualWelfare](https://github.com/facebookresearch/atlas-lean/blob/b2c84c034f2143cee7285ab95bb7097912ed5069/MathlibExt/GameTheory/MechanismDesign/VirtualWelfare.lean): `MathlibExt.GameTheory.MechanismDesign.SingleParameter.integral_sum_payment_eq`. Theorem 6.1 as stated in §6.2: continuous positive densities on compact intervals and BIC interim rules. It is an identity, and it subtracts the lowest types' utilities, which Boundary example 1 makes nonzero.
- [SingleItemOptimalAuction](https://github.com/facebookresearch/atlas-lean/blob/b2c84c034f2143cee7285ab95bb7097912ed5069/MathlibExt/GameTheory/MechanismDesign/SingleItemOptimalAuction.lean): `MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction.integral_sum_pay_le_optimal`, `MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction.isGreatest_optimalRevenue`, `MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction.isGreatest_optimalRevenueIcc`. Theorem 6.2 in the density model. Values have continuous positive densities on $[0, h_i]$ (or on $[a_i, b_i]$ with $a_i \ge 0$) and nondecreasing virtual values. The mechanisms have measurable feasible allocations, integrable payments and integrable fixed-report slices; they are BIC and interim IR on the stated support. Within it, the virtual-score auction attains the greatest expected revenue. Its tie rule looks only at the scores and gives the item to the least index among bidders tied for the highest strictly positive score.
- [VirtualRevenueBayes](https://github.com/facebookresearch/atlas-lean/blob/b2c84c034f2143cee7285ab95bb7097912ed5069/MathlibExt/GameTheory/MechanismDesign/VirtualRevenueBayes.lean): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_payment_le_virtualRevenue_ae`. One agent with a raw-regular law on $[0,\infty)$; atoms and unbounded support are allowed. It is an upper bound, not an identity, and it contains the boundary term of §6.4: the right limit of the revenue curve at quantile $0$, not the curve's value there. Payments are integrable, interim IR holds almost everywhere, and almost every true type weakly prefers truth to **every** nonnegative report. Its [tests](https://github.com/facebookresearch/atlas-lean/blob/b2c84c034f2143cee7285ab95bb7097912ed5069/MathlibExtTest/GameTheory/MechanismDesign/VirtualRevenueBayes.lean) check three cases:
  - a point mass at $3$, where the bound is attained;
  - the equal-revenue law of value $1/U$, where the boundary term is $1$ although the curve's value at $0$ is $0$;
  - a rule that is truthful only among carrier reports, to which the statement does not apply.
- [VirtualRevenueSupport](https://github.com/facebookresearch/atlas-lean/blob/b2c84c034f2143cee7285ab95bb7097912ed5069/MathlibExt/GameTheory/MechanismDesign/VirtualRevenueSupport.lean): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_payment_le_virtualRevenue_support`. A bound of the same kind under the weaker hypothesis that types in a full-measure carrier do not gain by reporting another carrier element. Its right side uses the rule's top and quantile allocations.
- The [tests](https://github.com/facebookresearch/atlas-lean/blob/b2c84c034f2143cee7285ab95bb7097912ed5069/MathlibExtTest/GameTheory/MechanismDesign/VirtualSurplusBound.lean) of the many-buyer bound linked above include an equal-revenue buyer next to a point mass, where dropping the boundary terms would give a false bound.

None of these raw-law statements asserts that an optimum is attained; Problem 6.5 is a case where no finite posted price attains the supremum over posted prices.
