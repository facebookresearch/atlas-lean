# Unit 1. Bayesian environment and incentives

[Course guide](README.md) · Next: [Unit 2. Benchmarks as mechanisms](unit-02-benchmarks-as-mechanisms.md)

## Learning objectives

After this unit a student can

1. state the single-item Bayesian environment precisely: values, independence, ex post feasibility
   of a lottery allocation, quasilinear utility;
2. tell apart dominant-strategy incentive compatibility with ex post individual rationality
   (DSIC, ex post IR) from Bayesian incentive compatibility with interim individual rationality
   (BIC, interim IR), and give a mechanism that is BIC but not DSIC;
3. derive a mechanism's interim allocation and payment by integrating over the other bidders'
   values, and say exactly where independence is used;
4. distinguish independent from identically distributed values, with examples of each failing
   without the other.

## Prerequisites

- Measure-theoretic probability: product measures, Fubini–Tonelli, integrability.
- No earlier unit.

## Notes

### 1.1 Environment

A *direct mechanism* for one item and bidders $N = \{1,\dots,n\}$ is a pair of measurable maps
$x : \mathbb{R}_{\ge0}^N \to [0,1]^N$ (allocation probabilities) and $t : \mathbb{R}_{\ge0}^N \to \mathbb{R}^N$
(payments). It is *ex post feasible* if $\sum_i x_i(b) \le 1$ for every report profile $b$: for
each profile, $x(b)$ describes a lottery over "bidder $i$ gets the item" and "nobody does". A
randomized mechanism with a random allocation and payment is reduced to this form by taking
conditional expectations given the reports; risk neutrality makes that reduction harmless for
incentives and revenue.

Bidder $i$ with value $v_i$ reporting $b_i$ while the others report $b_{-i}$ gets
$u_i(v_i; b_i, b_{-i}) = v_i x_i(b_i,b_{-i}) - t_i(b_i,b_{-i})$.

- **DSIC**: $u_i(v_i; v_i, b_{-i}) \ge u_i(v_i; b_i, b_{-i})$ for all $i, v_i, b_i, b_{-i}$.
- **Ex post IR**: $u_i(v_i; v_i, b_{-i}) \ge 0$ for all $i, v_i, b_{-i}$.

Given the prior $\mu = \bigotimes_i \mu_i$, define the interim rules

$$X_i(s) = \int x_i(s, v_{-i})\, d\mu_{-i}(v_{-i}), \qquad T_i(s) = \int t_i(s, v_{-i})\, d\mu_{-i}(v_{-i}),$$

whenever the slices are integrable, where $\mu_{-i} = \bigotimes_{j \ne i} \mu_j$.

- **BIC**: $v X_i(v) - T_i(v) \ge v X_i(s) - T_i(s)$ for all $i$ and all $v, s$ in the support of
  $\mu_i$.
- **Interim IR**: $v X_i(v) - T_i(v) \ge 0$ for every $v$ in the support of $\mu_i$.

Normalization ($t_i = 0$ whenever $x_i = 0$, or $U_i(\text{lowest type}) = 0$) is a property some
mechanisms have and some optimal-mechanism arguments impose; it is not part of the definition, and
Unit 6 needs mechanisms that leave rent to the lowest type.

### 1.2 From ex post to interim

**Proposition 1.1.** Let values be independent. If $(x,t)$ is DSIC and ex post IR, $x$ is
measurable and, for each $i$ and each report $s$ in the support of $\mu_i$, the slice
$v_{-i} \mapsto t_i(s, v_{-i})$ is $\mu_{-i}$-integrable, then $(X, T)$ is BIC and interim IR.

*Proof.* Fix $i$, $v$, $s$. DSIC gives, for every $v_{-i}$,
$v x_i(s, v_{-i}) - t_i(s, v_{-i}) \le v x_i(v, v_{-i}) - t_i(v, v_{-i})$.
Both sides are integrable in $v_{-i}$ ($x_i \in [0,1]$ is bounded and measurable; the payment
slices are integrable by hypothesis). Integrating against $\mu_{-i}$ and using linearity gives
$v X_i(s) - T_i(s) \le v X_i(v) - T_i(v)$. Ex post IR integrates the same way to interim IR. $\square$

Independence enters in one place: the conditional law of $v_{-i}$ given $v_i$ is $\mu_{-i}$ for
every $v_i$, so that "what bidder $i$ expects" is the same integral for every type. With
correlated values the interim rule of type $v$ integrates against the conditional law given $v$,
and the computation above compares integrals against different measures.

A second bookkeeping point matters when the profile law is written as one measure on
$\mathbb{R}^N$ rather than as $\mu_{-i}$: integrating $x_i(\mathrm{update}(v, i, s))$ against the
full product $\mu$ equals the integral against $\mu_{-i}$, because the $i$-th factor is a probability
measure and the integrand does not depend on $v_i$. This is Fubini for a product of probability
measures.

### 1.3 Independence is not identical distribution

Independence is a property of the joint law; identical distribution is a property of the
marginals. Each can hold without the other.

- Independent, not identical: $\mu_1 = \delta_1$, $\mu_2 = \delta_2$ (deterministic values 1 and 2).
- Identical marginals, not independent: two bits $B_1 = B_2 = B$ with $B \sim \mathrm{Bernoulli}(1/2)$.

## Boundary examples

1. **One buyer, threshold rule.** $x(b) = \mathbf{1}[b \ge \tau]$, $t(b) = \tau \mathbf{1}[b \ge \tau]$.
   Truthful reporting is optimal for every $\tau$, including $\tau$ equal to the value (the buyer
   is indifferent and the tie rule buys).
2. **Correlation breaks the product formula** (Problem 1.2).
3. **BIC does not imply DSIC** (Problem 1.5).

## Problems

**1.1 (short).** A buyer has deterministic value 3 and faces the rule of Boundary example 1 with
threshold $\tau$. For $\tau \in \{2, 3, 4\}$ compute the utility of every report $b \ge 0$, show
truthful reporting is optimal, and check ex post IR.

**1.2 (short).** Compare (a) two perfectly correlated bits $B_1 = B_2 = B$, $B \sim \mathrm{Bernoulli}(1/2)$,
with (b) two independent $\mathrm{Bernoulli}(1/2)$ bits. Show the marginals agree, compute the
probability that at least one bit is at least 1, and decide in which case
$1 - \prod_i \Pr(B_i < 1)$ is that probability.

**1.3 (short).** For $\mu_1 = \delta_1$, $\mu_2 = \delta_2$, show the values are independent and
not identically distributed, and compute $\Pr(\max(v_1, v_2) \ge p)$ for every $p$.

**1.4 (proof).** Prove Proposition 1.1, and show by example that the integrability hypothesis on
payment slices cannot be dropped without changing the meaning of $T_i$: give a DSIC mechanism and
a prior for which some payment slice is not integrable.
([Lean: `CourseUnit1Incentives`, Problem 1.4](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseUnit1Incentives.lean))

**1.5 (higher level).** Two bidders, independent values uniform on $\{0, 1\}$. Construct an ex post
feasible mechanism that is BIC and interim IR but not DSIC.
([Lean: `CourseUnit1Incentives`, Problem 1.5](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseUnit1Incentives.lean))

## Worked solutions

**1.1.** Utility of report $b$ is $3 - \tau$ if $b \ge \tau$, else $0$.
- $\tau = 2$: any $b \ge 2$ gives $1$, any $b < 2$ gives $0$; truthful $b = 3$ gives $1$, optimal.
- $\tau = 3$: $b \ge 3$ gives $0$, $b < 3$ gives $0$; truthful gives $0$, optimal (indifference).
  With ties buying the buyer wins and pays 3.
- $\tau = 4$: $b \ge 4$ gives $-1$, $b < 4$ gives $0$; truthful gives $0$, optimal.
Ex post IR: truthful utility is $\max(3 - \tau, 0) \ge 0$ in every case.

**1.2.** (a) $\Pr(B_1 = 1) = \Pr(B_2 = 1) = 1/2$ and $\Pr(\max \ge 1) = \Pr(B = 1) = 1/2$.
(b) Marginals are the same, and $\Pr(\max \ge 1) = 1 - (1/2)(1/2) = 3/4$. The formula
$1 - \prod_i \Pr(B_i < 1) = 3/4$ is correct only in (b). The marginals alone do not determine the
sale probability; the product formula of Unit 3 needs independence.

**1.3.** The product measure $\delta_1 \otimes \delta_2 = \delta_{(1,2)}$ is the joint law, so the
values are independent; the marginals differ. $\Pr(\max \ge p) = 1$ for $p \le 2$ and $0$ for
$p > 2$; and $1 - \Pr(v_1 < p)\Pr(v_2 < p)$ gives the same: for $p \le 1$ both factors are $0$, for
$1 < p \le 2$ the factors are $1$ and $0$, for $p > 2$ both are $1$.

**1.4.** The proof is in §1.2. For the example take two bidders, never allocate
($x \equiv 0$), and let bidder 1 receive a transfer equal to bidder 2's report:
$t_1(s, v_2) = -v_2$, $t_2 \equiv 0$. Bidder 1's utility $v_2$ does not depend on his own report,
so the mechanism is DSIC. It is ex post IR on nonnegative report profiles: bidder 1's truthful
utility is $v_2 \ge 0$ there. Ex post IR, as in §1.1, quantifies only over nonnegative values and
reports; at a negative report $v_2 = -1$ of bidder 2 the utility would be $-1$. With $\mu_2$ the
law with density $1/v^2$ on $[1,\infty)$, the extended expectation of the slice is
$\int t_1(s,\cdot)\, d\mu_2 = -\int_1^\infty v^{-1}\, dv = -\infty$ at every report $s$. So the
slice is not integrable (nor is $t_1$ jointly). The Bochner integral totalizes a non-integrable
function to $0$, so it reports $T_1(s) = 0$, and "$T_1$" no longer describes an expected payment.
The integrability hypothesis is what makes $T_i$ an expectation.

**1.5.** Let bidder 2 never receive the item and never pay. For bidder 1 set

| $(b_1, b_2)$ | $x_1$ | $t_1$ |
|---|---|---|
| $(0, 0)$ | $0$ | $0$ |
| $(0, 1)$ | $1/2$ | $0$ |
| $(1, 0)$ | $1$ | $1/2$ |
| $(1, 1)$ | $0$ | $0$ |

Feasible since $x_1 + x_2 \le 1$. Interim: $X_1(0) = 1/4$, $T_1(0) = 0$, $X_1(1) = 1/2$, $T_1(1) = 1/4$.
BIC for type 1: $1 \cdot 1/2 - 1/4 = 1/4 \ge 1 \cdot 1/4 - 0 = 1/4$. Type 0: $0 - 0 = 0 \ge 0 \cdot 1/2 - 1/4$.
Interim IR: utilities $0$ and $1/4$. Not DSIC: at $b_2 = 1$, type 1 reporting 1 gets $0$, reporting
0 gets $1/2$.

These checks are on the support $\{0, 1\}$. To compare all nonnegative types and reports, read a
report $b_i \ge 1$ as $1$ and $b_i < 1$ as $0$. A report $s$ then gives
$(X_1, T_1) = (1/2, 1/4)$ for $s \ge 1$ and $(1/4, 0)$ for $s < 1$. A type $v \ge 0$ gets
$v/2 - 1/4$ or $v/4$, and truthful reporting is optimal: $v/2 - 1/4 \ge v/4$ exactly when
$v \ge 1$. So the table is BIC and interim IR for every nonnegative type against every nonnegative
report. The threshold matters: with reports $b_i \ge 1/4$ read as $1$, the table is still BIC on
$\{0, 1\}$, but type $1/2$ gets $0$ by reporting truthfully and $1/8$ by reporting $0$.

## Lean cross-references (ATLAS at `94ece870`)

- `MD.QuasilinearMechanism` (module `MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean`):
  deterministic outcome map on real bid vectors, with allocations required to lie in the feasible set `X`
  at nonnegative bid profiles; with `MD.QuasilinearMechanism.IsDSIC`,
  `MD.QuasilinearMechanism.IsIndividuallyRational` and `MD.QuasilinearMechanism.IsNormalized`, whose
  values and bids are reals with nonnegativity hypotheses. A lottery allocation is modelled by taking
  `X` to be a set of probability vectors.
- `S.interimAlloc` and `S.interimPayment` (module `.../VirtualWelfare.lean`) integrate the rule
  against the whole profile law with coordinate `i` overwritten; for a product of probability
  laws this equals the $\mu_{-i}$ integral of §1.2.
- `S.IsIncentiveCompatibleOn` (module `.../SingleParameter.lean`) is BIC on an interval
  $[a,b]$ for a pair of interim rules $(Q,P)$.
- `MD.IsBayesIncentiveCompatible` and
  `MD.isBayesIncentiveCompatible_of_isDominantStrategyIncentiveCompatible` (module
  `.../RevelationPrinciple.lean`) are the finite-type, probability-mass version of DSIC implies
  BIC; they do not cover real-valued types with a measure.
- Proposition 1.1 is the bridge from `MD.QuasilinearMechanism.IsDSIC` (and
  `IsIndividuallyRational`) for real-valued independent types to `S.IsIncentiveCompatibleOn` of
  the mechanism's `S.interimAlloc` and `S.interimPayment` under a product law.

### Companion proofs

[Public proof snapshot](README.md#companion-link-status), 2026-12-06 (UTC):

- [InterimOfDominant](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/InterimOfDominant.lean) ([PR #19196](https://github.com/facebookresearch/atlas-lean/pull/19196), merged 2026-12-05 as `af04142d`): `MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism.isIncentiveCompatibleOn_interim_of_isDSIC`, `MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism.truthfulUtility_interim_nonneg_of_isIndividuallyRational`. Pointwise incentive inequalities remain valid after integration. Under product probability laws these are the bidder’s interim incentives.
