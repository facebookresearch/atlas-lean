# Unit 12. The tight optimal-auction gap for anonymous pricing (JQ, Theorem 1)

[Course guide](README.md) · Previous: [Unit 11. Tight gaps among simple mechanisms (J, Theorems 1–3)](unit-11-tight-simple-mechanism-gaps.md) · Next: [Unit 13. Known priors versus competition](unit-13-known-priors-vs-competition.md)

## Learning objectives

1. State JQ's Theorem 1, $\sup\mathrm{OPT}/\mathrm{AP} = C^*$, with its class (independent regular, any
   finite number of bidders) and its constant defined by a formula.
2. Explain the structure of the upper-bound proof (virtual-value CDFs, worst-case shapes, a
   potential argument that transforms any instance into a continuum) and why J's triangular
   reduction does not apply to OPT.
3. Derive the lower bound from J's Example 1, and explain why J's SPM upper bound does not transfer.
4. Work an inclusion countermodel to the inference "$\mathrm{SPM} \le c\,\mathrm{AP}$ on a class, hence
   $\mathrm{OPT} \le c\,\mathrm{AP}$".
5. Keep $C^*$ and its decimal approximations apart, and avoid hypotheses (positive density, compact
   support, genericity) that the theorem does not have.

## Prerequisites

- [Unit 6](unit-06-ic-virtual-surplus-and-the-optimal-auction.md) (virtual values, OPT for regular laws), [Unit 11](unit-11-tight-simple-mechanism-gaps.md) (Theorem 11.1, J's Lemma 1 and Example 1).

## Notes

### 12.1 Statement

$$C^* = 2 + \int_1^\infty\big(1 - e^{-Q(x)}\big)\,dx,\qquad
Q(x) = -\ln(1 - x^{-2}) - \tfrac12\sum_{k\ge1}\frac{x^{-2k}}{k^2} = -\ln(1 - x^{-2}) - \tfrac12\mathrm{Li}_2(x^{-2}).$$

**Theorem 12.1 (JQ, Theorem 1).** For a single item and independent regular values,
$\sup \mathrm{OPT}/\mathrm{AP} = C^*$.

Numerically $C^* = 2.62016\ldots$ The inequality is $\mathrm{OPT} \le C^*\,\mathrm{AP}$. The decimal
$2.6202$ exceeds $C^*$, so "$\mathrm{OPT} \le 2.6202\,\mathrm{AP}$" is a true but different statement,
and "$\sup \ge 2.6202$" is false. Neither decimal is the constant of the theorem.

$Q$ and J's $R(p) = -p\ln(1 - p^{-2})$ satisfy $R'(p) = pQ'(p) < 0$ (J, Fact 1):
$R' = -\ln(1 - p^{-2}) - \tfrac{2}{p^2 - 1}$, and with $z = p^{-2}$, $\tfrac{d}{dz}\mathrm{Li}_2(z) = -\ln(1-z)/z$,
$Q'(p) = -\tfrac{2}{p(p^2-1)} - \tfrac{\ln(1 - p^{-2})}{p}$, so $pQ' = R'$.

### 12.2 Upper bound: what changes from SPM to OPT

J's reduction (Lemma 2) works because SPM revenue depends on each law only through one
value–probability pair; squeezing each law to the triangle through that pair keeps the objective.
Myerson revenue depends on the whole law. JQ (§1.1) say this reduction "seems hopeless" for OPT
and instead: describe each law by its value CDF, its virtual-value CDF and its revenue curve (§2);
bound a worst-case revenue curve between its tangent and chord lines; and transform a feasible
instance step by step into a continuous instance, with a potential function that drops by a fixed
amount per step, so that the process ends with a continuum whose OPT is the integral in $C^*$.
The proof uses JQ's revenue-curve convention $r_i(0) = \lim_{p\to\infty}p(1 - F_i(p))$, which lets
unbounded laws such as $\mathrm{TRI}(\infty)$ in, and left-continuous CDFs.

### 12.3 Lower bound

On J's Example 1 instances (triangular, plus $\mathrm{TRI}(\infty)$ and a point mass at 1), Lemma 1
gives $\mathrm{OPT} = \mathrm{SPM}$ for triangular instances, and SPM approaches $C^*$ with
$\mathrm{AP} \le 1$. So $\sup\mathrm{OPT}/\mathrm{AP} \ge C^*$. As in Unit 11, $\mathrm{TRI}(\infty)$ is
handled by finite truncations; the supremum is approached, not attained.

### 12.4 What transfers and what does not

$\mathrm{SPM} \le \mathrm{OPT}$ on every instance (SPM is one feasible mechanism). So a lower-bound
family for $\mathrm{SPM}/\mathrm{AP}$ is a lower-bound family for $\mathrm{OPT}/\mathrm{AP}$, and an upper
bound for $\mathrm{OPT}/\mathrm{AP}$ bounds $\mathrm{SPM}/\mathrm{AP}$. The converse inference, from
$\sup\mathrm{SPM}/\mathrm{AP} = C^*$ to $\mathrm{OPT} \le C^*\mathrm{AP}$, is invalid: a supremum over a
smaller family of mechanisms does not bound a supremum over a larger one. Theorem 12.1 is a separate
theorem with a separate proof, and the coincidence of the two constants is its content.

## Boundary examples

1. **Inclusion countermodel.** Two i.i.d. $U[0,1]$ bidders: $\mathrm{AP} = 2/(3\sqrt3)$,
   $\mathrm{SPM} = 25/64$, $\mathrm{OPT} = 5/12$. On this instance
   $\mathrm{SPM}/\mathrm{AP} = 75\sqrt3/128 \approx 1.0149$ while $\mathrm{OPT}/\mathrm{AP} = 5\sqrt3/8 \approx 1.0825$.
2. **Artificial hypotheses.** A version of Theorem 12.1 for laws with continuous positive densities on
   compact intervals excludes every triangular law (atom at the top) and $\mathrm{TRI}(\infty)$
   (unbounded support), which are exactly the extremal instances. Such a version needs a limiting
   argument to recover the theorem, and on its own does not identify the supremum.

## Problems

**12.1 (short).** Compute $C^*$ to five digits. Then prove $C^* < e$ and compare $C^*$ with the value
of the author-version formula for $\rho$ (Unit 10, §10.4), using only bounds that do not depend on
rounding.

**12.2 (short).** Verify $R' = pQ'$ at $p = 2$ numerically.

**12.3 (proof).** Prove $\sup_{\mathcal{C}} \mathrm{SPM}/\mathrm{AP} \le \sup_{\mathcal{C}}\mathrm{OPT}/\mathrm{AP}$ for
every class $\mathcal{C}$, and construct, for the class of i.i.d. uniform two-bidder instances,
an instance where the two ratios differ.

**12.4 (proof).** For a finite triangular instance with $v_1 > \dots > v_n$, compute the revenue of
posting $v_i$ to bidder $i$ in that order, and say what J's Lemma 1 adds to that computation.

**12.5 (higher level).** J's Lemma 2 replaces each law $\mu_i$ by $\mathrm{TRI}(p_i^*, s_i)$, where $p_i^*$ is
the price an optimal SPM offers bidder $i$ and $s_i = \mu_i([p_i^*,\infty))$. For two i.i.d. $U[0,1]$
bidders, carry out this replacement and compare SPM and OPT before and after. Explain why the reduction
cannot be used to bound OPT.

## Worked solutions

**12.1.** Numerically $C^* = 2.62016$. A bound free of rounding: $f(x) = 1 - e^{-Q(x)}$ is decreasing
because $Q$ is, so on $[1, 1.05]$ use $f \le 1$; on $[1.05, 30]$ use the upper Riemann sum with step
$1/100$ and left endpoints, evaluating $Q$ at each grid point from above by the series and tail bound of
Unit 10, §10.4, in interval arithmetic; and on $[30, \infty)$ use $f \le Q$ and
$\int_X^\infty Q = \sum_k \frac{X^{1-2k}}{2k^2} \le \frac{1}{2X(1 - X^{-2})}$ (term by term, since
$(\tfrac1k - \tfrac1{2k^2})/(2k-1) = \tfrac{1}{2k^2}$). The total gives $C^* < 2.63$. With
$e > \sum_{k=0}^{24} 1/k! > 2.718281$ this proves $C^* < e$, and with Unit 10, §10.4, $C^* < 2.63 < 2.7183864$,
below the author-version value of $\rho$. That $C^* \le \rho$ also follows from the theorems, since
$\mathrm{OPT} \le \mathrm{EAR}$; the computation shows the inequality is strict, by more than $0.08$.

**12.2.** $R'(2) = -\ln(3/4) - 2/3 = -0.37898$; $Q'(2) = -\tfrac{2}{6} - \tfrac{\ln(3/4)}{2} = -0.18949$; $2Q'(2) = R'(2)$.

**12.3.** Pointwise $\mathrm{SPM}(\mu) \le \mathrm{OPT}(\mu)$, divide by $\mathrm{AP}(\mu) > 0$ and take suprema.
For two i.i.d. $U[0,1]$ bidders the optimal SPM offers $5/8$ then $1/2$ and earns $25/64 < 5/12$.

**12.4.** Bidder $i$ is reached when bidders $1,\dots,i-1$ refused, with probability
$\prod_{j<i}(1-q_j)$, and accepts $v_i$ with probability $\Pr(\mathrm{TRI}(v_i,q_i) \ge v_i) = q_i$ (the atom),
so the revenue is $\sum_i v_iq_i\prod_{j<i}(1-q_j)$. J's Lemma 1 (proved in J, Appendix B; not proved in
this course) states that this is also the optimal revenue and the optimal SPM revenue. The intuition J
give (Remark 1) is that each triangular law has negative virtual value below its atom and virtual value
$v_i$ at it, so the sequential offers serve the largest nonnegative virtual value; the course's Theorem
6.2 does not supply this, because it is proved only for continuous densities on compact intervals and
triangular laws have an atom (Unit 6, §6.4).

**12.5.** The optimal SPM offers $p_1^* = 5/8$ to the first bidder and $p_2^* = 1/2$ to the second
(Problem 12.3), with acceptance probabilities $s_1 = 3/8$ and $s_2 = 1/2$, and earns
$\tfrac58\cdot\tfrac38 + \tfrac58\cdot\tfrac12\cdot\tfrac12 = \tfrac{25}{64}$. The replacement is the instance
$\mathrm{TRI}(5/8, 3/8)$, $\mathrm{TRI}(1/2, 1/2)$. Offering each bidder the same price keeps each acceptance
probability, so its SPM revenue is still at least $25/64$; and by J's Lemma 1 (proved in J, Appendix B,
not in this course) its OPT equals the revenue of posting $5/8$ then $1/2$, which is $25/64$. So
$\mathrm{SPM}$ is unchanged at $25/64$ while $\mathrm{OPT}$ drops from $5/12$ (Unit 14) to $25/64$. The reduction
preserves the SPM objective by construction and can lower OPT, so a bound proved on triangular
instances for OPT says nothing about the original instance; this is why JQ prove Theorem 12.1 by another
route (§12.2).

## Lean cross-references (ATLAS at `94ece870`)

- `S.integral_payment_mul_density_le_postedPrice` is the one-bidder optimal auction on a compact interval
  with positive continuous density; Boundary example 2 explains why statements of this shape do not cover
  the extremal instances of this unit.

### Companion proofs

[Public proof snapshot](README.md#companion-link-status), 2026-12-06 (UTC):

- [SequentialPostedPriceRevenue](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/SequentialPostedPriceRevenue.lean) ([PR #19192](https://github.com/facebookresearch/atlas-lean/pull/19192), merged 2026-12-05 as `74f4c0eb`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousPricingBenchmark_le_sequentialPostedPriceBenchmark`. This covers a class inclusion; it does not derive a sharp upper bound on OPT/AP.
- [AnonymousPricingConstant](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/AnonymousPricingConstant.lean) ([PR #19299](https://github.com/facebookresearch/atlas-lean/pull/19299), merged 2026-12-05 as `a7b90e47`): `MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.cStar`, `MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.Q_eq_setIntegral`. This covers the integral defining the constant and its relation to the series, not the auction upper bound.
- [JQContinuum](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/JQContinuum.lean) ([PR #19368](https://github.com/facebookresearch/atlas-lean/pull/19368), merged 2026-12-05 as `02aef78e`): `MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.tendsto_contGridObjective`, `MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.continuumObjective_eq_contValue`, `MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.strictAntiOn_continuumObjective`. For every cutoff $\gamma \ge 1$, the objectives of JQ’s finite triangular grid instances converge to $2 + \int_1^\infty\big(1 - e^{-Q(\max(x,\gamma))}\big)\,dx$, the limiting continuum objective equals this closed form, and it strictly decreases in $\gamma$; at $\gamma = 1$ it is $C^*$ (`MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.contValue_one` in [AnonymousPricingConstant](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/AnonymousPricingConstant.lean) at the same revision). This covers the continuum objective only. It does not prove a bound on OPT/AP in either direction.
- [JQDiminishSlack](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/JQDiminishSlack.lean) ([PR #21135](https://github.com/facebookresearch/atlas-lean/pull/21135), merged 2026-12-06 as `449f0e40`): `MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.le_slack_of_diminish`. This proves inequality (8) of JQ Lemma 22 at one price, given the one-buyer slack, the parameter bounds, and the explicit formula for the updated value. It does not supply the global induction hypothesis or prove the sharp auction bound.
