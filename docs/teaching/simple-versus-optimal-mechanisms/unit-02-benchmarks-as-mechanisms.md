# Unit 2. Benchmarks as mechanisms

[Course guide](README.md) · Previous: [Unit 1. Bayesian environment and incentives](unit-01-bayesian-environment-and-incentives.md) · Next: [Unit 3. Sale events, atoms and coupling](unit-03-sale-events-atoms-and-coupling.md)

## Learning objectives

1. Define OPT, AP, AR, SPM and personalized reserves as rules on report profiles, not as revenue
   numbers, and write each one's allocation and payment.
2. Prove that first-acceptance rules are ex post feasible, DSIC and ex post IR.
3. Prove that AP is the SPM with constant prices, and that AR is the second-price auction with
   personalized reserves all equal to one number.
4. Prove that for a fixed $r \ge 0$, AR with reserve $r$ collects at least as much as AP at price
   $r$ on every profile, and explain why the two are still different mechanisms.
5. Show by example that neither AR nor SPM dominates the other.

## Prerequisites

- [Unit 1](unit-01-bayesian-environment-and-incentives.md) (DSIC, ex post IR, feasibility).
- `MD.QuasilinearMechanism`, `MD.QuasilinearMechanism.vickrey` and the root
  `vickreyWinner` / `vickreyPrice` (Lean cross-references below).

## Notes

### 2.1 The rules

Reports $b \in \mathbb{R}_{\ge0}^N$; ties buy.

- **Sequential posted pricing** $\mathrm{SPM}(\sigma, p)$: an order $\sigma$ of $N$ and prices
  $p \in \mathbb{R}_{\ge0}^N$. Bidder $\sigma(1)$ is offered $p_{\sigma(1)}$; if $b_{\sigma(1)} \ge p_{\sigma(1)}$
  he buys at that price and the mechanism stops; otherwise $\sigma(2)$ is offered $p_{\sigma(2)}$,
  and so on.
- **Anonymous pricing** $\mathrm{AP}(p)$: $\mathrm{SPM}(\sigma, (p,\dots,p))$ for a fixed order $\sigma$.
- **Second price with personalized reserves** $r \in \mathbb{R}_{\ge0}^N$, *eager* form: the
  eligible set is $E = \{i : b_i \ge r_i\}$; if $E = \emptyset$ there is no sale; otherwise the
  highest eligible bidder (ties by a fixed rule) wins and pays
  $\max(r_{\text{winner}}, \max_{j \in E \setminus \{\text{winner}\}} b_j)$, the inner max being
  $-\infty$ on an empty set. The *lazy* form runs the second-price auction on all bidders and
  sells to its winner only if he clears his own reserve, at
  $\max(r_{\text{winner}}, \text{second-highest bid})$.
- **Anonymous reserve** $\mathrm{AR}(r)$: personalized reserves with $r_i = r$ for all $i$.
- **OPT**: the supremum of expected revenue over all BIC, interim IR, ex post feasible mechanisms
  with integrable payments (Unit 6 identifies it for regular laws).

### 2.2 First acceptance

**Proposition 2.1.** Every $\mathrm{SPM}(\sigma, p)$ is ex post feasible, DSIC and ex post IR.

*Proof.* At most one bidder buys, since the mechanism stops at the first acceptance, so
$\sum_i x_i \le 1$. Fix bidder $i$ and the other reports. Whether $i$ is reached depends only on
the reports of bidders before $i$ in $\sigma$, not on $b_i$. If $i$ is not reached his utility is 0
whatever he reports. If he is reached he faces a take-it-or-leave-it offer $p_i$: reporting
$b_i \ge p_i$ gives $v_i - p_i$, reporting $b_i < p_i$ gives 0. Truthful reporting yields
$\max(v_i - p_i, 0)$, which is the larger of the two and is nonnegative. $\square$

**Proposition 2.2.** The revenue of $\mathrm{AP}(p)$ on profile $b$ is $p \cdot \mathbf{1}[\max_i b_i \ge p]$,
whatever the order. The winner's identity depends on the order.

*Proof.* The item is sold iff some bidder is reached and accepts, iff some bidder has $b_i \ge p$
(the first such bidder in order is reached, since all before him refused). The price is $p$. $\square$

**Proposition 2.3.** With $r_i = r$ for all $i$, the eager and lazy forms coincide, and both equal
$\mathrm{AR}(r)$ as defined in the course guide.

*Proof.* The overall highest bidder is eligible iff some bidder is. If so, the eager winner is the
overall highest (same tie rule) and pays $\max(r, b_{(2)}\mathbf{1}[b_{(2)} \ge r])$ which is
$\max(r, b_{(2)})$, where $b_{(2)}$ is the second-highest bid; the lazy form charges the same. $\square$

With personalized reserves the forms differ: values $(5, 4)$ and reserves $(6, 3)$ give no sale in
the lazy form (the top bidder misses his reserve) and a sale to bidder 2 at 3 in the eager form.

**Proposition 2.4.** For $r \ge 0$ and every profile $b$, $\mathrm{AR}(r)(b) \ge \mathrm{AP}(r)(b)$
(revenues).

*Proof.* If $\max_i b_i < r$ both are 0. Otherwise AP collects $r$ and AR collects
$\max(r, b_{(2)}) \ge r$. $\square$

Proposition 2.4 is a statement about revenue on each profile. The mechanisms differ in winners
and payments, as the next example shows, and $\mathrm{AR}(r) \ge \mathrm{AP}(r)$ for each $r$ gives
$\sup_r \mathrm{AR}(r) \ge \sup_r \mathrm{AP}(r)$, nothing more.

## Boundary examples

1. Profile $(5, 4)$, $r = 2$: $\mathrm{AP}(2)$ collects 2 from bidder 1 if he is first in order,
   from bidder 2 if she is first; $\mathrm{AR}(2)$ sells to bidder 1 at 4.
2. Equal values $(5,5)$, $r = 5$: both collect 5; AR's winner is set by the tie rule and pays 5
   (the other eligible bid).
3. Empty market $n = 0$: no sale under any rule, even at price 0.
4. One bidder: $\mathrm{AR}(r) = \mathrm{AP}(r)$ on every profile, both equal to a posted price $r$.
   The second-price auction with no reserve and one bidder gives the item away at price 0.

## Problems

**2.1 (short).** For profile $(5,4)$ and $r = 2$ list the winner and payment under $\mathrm{AP}(2)$
for both orders, and under $\mathrm{AR}(2)$.

**2.2 (short).** Show that with one bidder, $\mathrm{AR}(r)$ and $\mathrm{AP}(r)$ agree on every
profile, and compute the revenue of the second-price auction with no reserve.

**2.3 (proof).** Prove Propositions 2.1 and 2.4.

**2.4 (proof).** Prove that SPM is not dominated by AR and AR is not dominated by SPM: find
independent instances with $\sup \mathrm{SPM} > \sup \mathrm{AR}$ and with
$\sup \mathrm{AR} > \sup \mathrm{SPM}$.

**2.5 (higher level).** Give personalized reserves and a profile on which the eager and lazy forms
differ in winner, and show the eager form is DSIC.

## Worked solutions

**2.1.** Order (1,2): bidder 1 accepts at 2. Order (2,1): bidder 2 accepts at 2. $\mathrm{AR}(2)$:
both eligible, bidder 1 wins and pays $\max(2, 4) = 4$. Revenues 2, 2 and 4; Proposition 2.4 holds
with strict inequality.

**2.2.** With one bidder the eligible set is $\{1\}$ iff $b_1 \ge r$, and the price is $r$: the
same rule as a posted price $r$. With no reserve ($r = 0$), the single bidder always wins and pays
0. In ATLAS, `vickreyPrice` is defined as $0$ when no other bidder exists, which matches.

**2.3.** In §2.2.

**2.4.** *SPM beats AR.* Bidder A has value 1; bidder B has the capped equal-revenue law
$\Pr(B \ge x) = 1/x$ for $1 \le x \le 4$, with an atom $1/4$ at 4. SPM offering 4 to B and then
1 to A collects $4 \cdot \tfrac14 + 1 \cdot \tfrac34 = \tfrac74$. Every $\mathrm{AR}(r)$ collects
at most 1: for $r \le 1$ both bidders are eligible and the second-highest value is $1$ always; for
$1 < r \le 4$ only B can be eligible and $r \Pr(B \ge r) = 1$; for $r > 4$ nobody is. (Unit 9 works
this instance fully.)

*AR beats SPM.* Two i.i.d. uniform $[0,1]$ values. $\mathrm{AR}(1/2) = 5/12$ (Unit 14). An SPM offers
$p_1$ to the first bidder and, if refused, $p_2$ to the second: revenue
$p_1(1 - p_1) + p_1 \cdot p_2(1 - p_2)$. The last offer is optimally $p_2 = 1/2$, giving
$p_1(1 - p_1) + p_1/4$, maximized at $p_1 = 5/8$ with value $25/64 < 5/12$.

**2.5.** Values $(5,4)$, reserves $(6,3)$: lazy form, bidder 1 is the overall winner but misses
his reserve, no sale; eager form, only bidder 2 is eligible and buys at 3. The eager form is DSIC:
fixing others, bidder $i$ wins iff $b_i \ge r_i$ and $b_i$ beats every eligible competitor (with
the tie rule), and pays the smallest such winning bid, $\max(r_i, \max_{j \in E \setminus i} b_j)$;
a threshold rule paying its threshold is DSIC by the argument of Proposition 2.1.

## Lean cross-references (ATLAS at `94ece870`)

- `MD.QuasilinearMechanism.vickrey`, `MD.QuasilinearMechanism.vickrey_isDSIC`,
  `MD.QuasilinearMechanism.vickrey_isIndividuallyRational`,
  `MD.QuasilinearMechanism.vickrey_isNormalized` (module `.../QuasilinearMechanism.lean`): the
  second-price auction with no reserve.
- Root-namespace `vickreyWinner`, `vickreyPrice`, `vickreyWinner_max`, `vickrey_truthful_dominant`,
  `vickrey_ir` (module `MathlibExt/GameTheory/Mechanisms/Vickrey.lean`): the winner is the least
  index attaining the maximal bid, the price is the largest other bid or 0 when there is no other
  bidder; `vickrey_truthful_dominant` and `vickrey_ir` assume $2 \le n$.
- `MD.QuasilinearMechanism.firstPrice_not_isDSIC`: a non-example for Proposition 2.1's argument.

### Companion proofs

[Public proof snapshot](README.md#companion-link-status), 2026-12-06 (UTC):

- [PersonalizedSequentialPostedPrice](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/PersonalizedSequentialPostedPrice.lean) ([PR #19091](https://github.com/facebookresearch/atlas-lean/pull/19091), merged 2026-12-04 as `58950eab`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPrice`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sum_pay_sequentialPostedPrice_const`. This covers an actual one-item mechanism, including a constant-offer simulation.
- [PersonalizedReserve](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/PersonalizedReserve.lean) ([PR #19176](https://github.com/facebookresearch/atlas-lean/pull/19176), merged 2026-12-05 as `217561ec`): `MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.eagerReserve`, `MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.lazyReserve`, `MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.anonymousReserve_revenue_ge`. This covers eager versus lazy filtering; the last theorem is a payment inequality, not an identity.
- [PersonalizedReserveBenchmark](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/PersonalizedReserveBenchmark.lean) ([PR #19290](https://github.com/facebookresearch/atlas-lean/pull/19290), merged 2026-12-05 as `632f656a`): `MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.anonymousReserveBenchmark_le_personalized`, `MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.anonymousReceipt_le_reserveReceipt`. This covers constant-vector inclusion and pointwise payment dominance, two different claims.

**Merged after the snapshot; linked on `main` at [`b2c84c03`](README.md#companion-link-status):**

- [UniformTwoSequentialPostedPrice](https://github.com/facebookresearch/atlas-lean/blob/b2c84c034f2143cee7285ab95bb7097912ed5069/MathlibExt/GameTheory/MechanismDesign/UniformTwoSequentialPostedPrice.lean) ([PR #21306](https://github.com/facebookresearch/atlas-lean/pull/21306), merged 2026-12-06 as `eb9b3227`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_sequentialPostedPriceBenchmark`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceBenchmark_anonymousReserveBenchmark_incomparable`. For Exercise 2.4, the best fixed sequence over both orders and all nonnegative offers earns $25/64$ for two independent uniform buyers. The anonymous reserve earns $5/12$. A capped equal-revenue buyer paired with a deterministic one gives the opposite strict comparison.
