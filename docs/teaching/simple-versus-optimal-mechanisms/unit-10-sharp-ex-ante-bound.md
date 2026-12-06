# Unit 10. The sharp ex ante bound

[Course guide](README.md) · Previous: [Unit 9. Hartline–Roughgarden: anonymous reserves and monopoly reserves](unit-09-hartline-roughgarden.md) · Next: [Unit 11. Tight gaps among simple mechanisms (J, Theorems 1–3)](unit-11-tight-simple-mechanism-gaps.md)

## Learning objectives

1. State A's theorem: for independent regular values, $\sup \mathrm{EAR}/\mathrm{AP} = \rho$, with
   $\rho$ given by an explicit formula.
2. Prove the reduction of a regular instance to a triangular one that keeps EAR and lowers every
   anonymous-price receipt.
3. Normalize $\mathrm{AP} = 1$, write the program over triangular instances, and follow the passage
   to a continuum of small bidders and back to finite approximating families.
4. Record $\rho$ by its defining formula, report how the source evaluates it, and bound the
   author-version formula by exact rational arithmetic.
5. Show regularity is necessary, and that the bound $\mathrm{OPT} \le \rho\,\mathrm{AP}$ obtained this
   way is not tight for $\mathrm{OPT}/\mathrm{AP}$.

## Prerequisites

- [Unit 7](unit-07-ex-ante-relaxation.md) (EAR, Theorem 7.2), [Unit 8](unit-08-constructive-ap-bound.md) (Theorem 8.1, the constant 4), [Unit 5](unit-05-quantiles-and-revenue-curves.md) (triangular laws, Lemma 5.1),
  [Unit 3](unit-03-sale-events-atoms-and-coupling.md) (Proposition 3.1).

## Notes

### 10.1 The theorem

$$V(p) = p\ln\frac{p^2}{p^2 - 1},\qquad Q(p) = \int_p^\infty -\frac{V'(v)}{v}\,dv\qquad (p > 1).$$

**Theorem 10.1 (A, Theorem 3.1).** For a single item and independent regular values,
$\sup \mathrm{EAR}/\mathrm{AP} = \rho$. The formula above, $\rho = 1 + V(Q^{-1}(1))$, is the one in the author
version (arXiv:1507.02615, Theorem 1.1). Consequently
$\mathrm{OPT} \le \rho\,\mathrm{AP} \le \rho\,\mathrm{AR}$.

$V$ and $Q$ are decreasing on $(1,\infty)$ with $Q(1^+) = \infty$ and $Q(\infty) = 0$ (A, Lemma 3.4 of
the arXiv version), so $Q^{-1}(1)$ is well defined. $V$ is the function J call $R$, and
$Q(p) = -\ln(1 - p^{-2}) - \tfrac12\sum_{k\ge1}k^{-2}p^{-2k}$ is J's $Q$ (Unit 12 checks $R' = pQ'$).

### 10.2 Reduction to triangular instances

**Lemma 10.2.** Let $\mu_1,\dots,\mu_n$ be regular and $q$ a feasible choice of quantiles with every
$q_i > 0$ (drop zero coordinates first) and values $v_i = v_i(q_i)$. The triangular instance
$\mathrm{TRI}(v_i, q_i)$ satisfies $\sum_i v_iq_i \le \mathrm{EAR}(\mathrm{TRI}) \le \mathrm{EAR}(\mu)$, with equality
throughout when $q$ is EAR-optimal for $\mu$, and for every $p \ge 0$ its anonymous-price receipt is
at most that of $\mu$.

*Proof.* The revenue curve of $\mathrm{TRI}(v_i,q_i)$ is the triangle through $(0,0)$, $(q_i, v_iq_i)$,
$(1,0)$. $P_i$ is concave with $P_i(q_i) = v_iq_i$, $P_i(0^+) \ge 0$, $P_i(1) \ge 0$, so the triangle
lies below $P_i$. Hence EAR of the triangular instance is at most EAR of $\mu$, and at least
$\sum_i v_iq_i$ by choosing the same quantiles. A pointwise smaller revenue curve means a pointwise
smaller acceptance probability at every price (curve $= p\cdot$ acceptance at the quantile where the
value is $p$), i.e. first-order stochastic domination, and Proposition 3.2 gives the receipt
comparison. $\square$

### 10.3 The program

Scale so that $\mathrm{AP} = 1$. For a triangular instance with $v_1 \ge \dots \ge v_n$, the
constraint $p(1 - \prod_i \Pr(v_i < p)) \le 1$ for all $p$ becomes, for $p > 1$,
$\sum_{i : v_i \ge p}\ln\big(1 + \tfrac{v_iq_i}{(1-q_i)p}\big) \le -\ln(1 - 1/p)$, and the objective is
$\sum_i v_iq_i$ subject to $\sum_i q_i \le 1$. A shows that the optimum is approached by a
continuum: one bidder with $v \to \infty$, $q \to 0$, $vq \to 1$ (the "1" in $1 + V$), and for each
$v \ge p^*$ an infinitesimal bidder $\mathrm{TRI}(v, -V'(v)\,dv / v)$, whose total capacity is
$Q(p^*)$ and total objective $V(p^*)$. The capacity constraint binds at $Q(p^*) = 1$. A's Lemma 4.1
(arXiv numbering) discretizes the continuum into finite feasible instances whose ratio exceeds
$\rho - \varepsilon$: the supremum is approached, not attained.

### 10.4 The value of $\rho$

A's journal abstract says the formula for $\rho$ "numerically evaluates to $e$", and the journal
introduction says it "numerically evaluates to $e \approx 2.718$ (and verified 16 digits of precision)".
The course states the constant as $\rho$ throughout and uses no identity $\rho = e$.

**Bounds for the author-version formula.** Take $V$ and $Q$ as displayed in §10.1, the author version's
Theorem 1.1. With $z = p^{-2} \in (0,1)$,

$$V(p) = -p\ln(1 - z) = p\sum_{k\ge1}\frac{z^k}{k},\qquad
Q(p) = -\ln(1-z) - \tfrac12\mathrm{Li}_2(z) = \sum_{k\ge1} z^k\Big(\frac1k - \frac1{2k^2}\Big),$$

the second because both sides have derivative $V'(p)/p$ and tend to 0 as $p \to \infty$ (J, Fact 1). All
coefficients are positive and at most $1/k$, so for every $N$, with $L_N = \sum_{k\le N} z^k/k$,
$Q_N = \sum_{k\le N} z^k(\tfrac1k - \tfrac1{2k^2})$ and $\delta_N = \dfrac{z^{N+1}}{(N+1)(1-z)}$,

$$L_N \le -\ln(1-z) \le L_N + \delta_N,\qquad Q_N \le Q(p) \le Q_N + \delta_N .$$

Let $p_L = 1.131566658$ and $p_U = 1.131566660$ (exact decimals) and $N = 145$. Exact rational arithmetic
gives $Q_N(p_L) > 1$ and $Q_N(p_U) + \delta_N(p_U) < 1$. Since $Q$ is decreasing, $p_L < Q^{-1}(1) < p_U$;
since $V$ is decreasing,

$$1 + p_U L_N(p_U) \;\le\; \rho \;\le\; 1 + p_L\big(L_N(p_L) + \delta_N(p_L)\big),$$

and the two ends evaluate to give $2.7183864 < \rho < 2.7183866$. Separately,
$e = \sum_{k\ge0} 1/k! < \sum_{k=0}^{24} 1/k! + 2/25! < 2.7182819$. So the author-version formula
evaluates to a number strictly between $2.7183864$ and $2.7183866$, which is not $e$. This bound concerns
the author-version formula only. It does not reproduce the journal introduction's numerical statement,
and the course does not know how the journal's final statement of Theorem 3.1 writes the formula.

The following standard-library Python program performs the exact computation.

```python
from fractions import Fraction as Fr
from math import factorial

N = 145

def series(p):
    z = 1 / (p * p)
    L = Q = Fr(0)
    zk = Fr(1)
    for k in range(1, N + 1):
        zk *= z
        L += zk / k
        Q += zk * (Fr(1, k) - Fr(1, 2 * k * k))
    return L, Q, zk * z / ((N + 1) * (1 - z))

pL, pU = Fr(1131566658, 10**9), Fr(1131566660, 10**9)
L_lo, Q_lo, d_lo = series(pL)
L_hi, Q_hi, d_hi = series(pU)
assert Q_lo > 1 and Q_hi + d_hi < 1
assert Fr(27183864, 10**7) < 1 + pU * L_hi
assert 1 + pL * (L_lo + d_lo) < Fr(27183866, 10**7)
assert sum(Fr(1, factorial(k)) for k in range(25)) + Fr(2, factorial(25)) < Fr(27182819, 10**7)
print("2.7183864 < rho < 2.7183866 and e < 2.7182819")
```

### 10.5 Necessity of regularity

Bidder $i \in \{1,\dots,n\}$ has value $H^i$ with probability $H^{-i}$ and 0 otherwise, $H \ge 2$.
These laws are irregular (support $\{0, H^i\}$ has a gap). $\mathrm{EAR} \ge \sum_i H^i\cdot H^{-i} = n$
(the quantiles sum to less than 1). The best anonymous price is some $H^k$ and earns
$H^k(1 - \prod_{i\ge k}(1 - H^{-i})) \le H^k\sum_{i\ge k}H^{-i} \le H/(H-1)$. So
$\mathrm{EAR}/\mathrm{AP} \ge n(H-1)/H \to n$. (Unit 5, §5.6, has the same phenomenon for SPM.)

### 10.6 Not tight for OPT

On A's worst-case continuum the optimal auction earns less than EAR. The author version
(arXiv:1507.02615, §1) reports that on the worst-case instance of its theorem the approximation factors
of anonymous reserve and anonymous pricing are 2 and 2.23; the journal version obtains the 2.23 figure by
simulation (§7). JQ (Unit 12) show the exact supremum of $\mathrm{OPT}/\mathrm{AP}$ is
$C^* \approx 2.6202 < \rho$.

## Problems

**10.1 (short).** Compute $V(2)$, $Q(2)$ and check that $V$ and $Q$ are decreasing at $p = 2$.

**10.2 (short).** For the irregular family of §10.5 with $n = 3$, $H = 10$, compute EAR and AP exactly.

**10.3 (proof).** Prove Lemma 10.2.

**10.4 (proof).** Derive the constraint of §10.3 from $\mathrm{AP}(p) \le 1$ for a triangular instance.

**10.5 (higher level).** Show that $Q^{-1}(1)$ is well defined, using that $V$ and $Q$ are decreasing on
$(1,\infty)$ with $Q(1^+) = \infty$ and $Q(\infty) = 0$. Then justify each step of the bound in §10.4:
the series for $V$ and $Q$, the tail bound $\delta_N$, and the bound for $e$.

## Worked solutions

**10.1.** $V(2) = 2\ln(4/3) \approx 0.5754$. $Q(2) = -\ln(3/4) - \tfrac12\mathrm{Li}_2(1/4) \approx 0.2877 - 0.1339 = 0.1539$.
$V'(p) = \ln\tfrac{p^2}{p^2-1} - \tfrac{2}{p^2-1}$; $V'(2) = 0.2877 - 0.6667 < 0$, $Q'(2) = V'(2)/2 < 0$.

**10.2.** $\mathrm{EAR} = 3$ (quantiles $10^{-1} + 10^{-2} + 10^{-3} < 1$, each term 1). Candidate prices
$10, 100, 1000$: $\mathrm{AP}(1000) = 1$; $\mathrm{AP}(100) = 100(1 - 0.99\cdot0.999) = 1.099$;
$\mathrm{AP}(10) = 10(1 - 0.9\cdot0.99\cdot0.999) = 1.09891$. So $\mathrm{AP} = 1099/1000$ and the ratio is
$3000/1099 \approx 2.73$.

**10.3.** In §10.2.

**10.4.** For $v_i \ge p$ (and $p \le v_i$), $\Pr(v_i < p) = \tfrac{(1-q_i)p}{(1-q_i)p + v_iq_i} = \big(1 + \tfrac{v_iq_i}{(1-q_i)p}\big)^{-1}$;
for $v_i < p$ it is 1. Then $p(1 - \prod) \le 1$ iff $\prod \ge 1 - 1/p$ iff
$\sum_{v_i \ge p}\ln(1 + \tfrac{v_iq_i}{(1-q_i)p}) \le -\ln(1 - 1/p)$ for $p > 1$; for $p \le 1$ it holds trivially.

**10.5.** $Q$ is continuous and strictly decreasing on $(1,\infty)$ (its derivative is $V'(p)/p < 0$) with
limits $\infty$ at $1^+$ and $0$ at $\infty$, so by the intermediate value theorem there is exactly one
$p^*$ with $Q(p^*) = 1$. Series: $-\ln(1-z) = \sum_k z^k/k$ for $0 < z < 1$, and
$\mathrm{Li}_2(z) = \sum_k z^k/k^2$; the closed form of $Q$ follows from $R' = pQ'$ (J, Fact 1) and the limits
at $\infty$. Tail: every coefficient is at most $1/k \le 1/(N+1)$ for $k > N$, so the tail is at most
$\frac{1}{N+1}\sum_{k > N} z^k = \frac{z^{N+1}}{(N+1)(1-z)}$; the partial sums are lower bounds because all
terms are positive. For $e$: $\sum_{k\ge25} 1/k! \le \frac1{25!}\sum_{j\ge0} 26^{-j} < \frac{2}{25!}$. The
two monotonicity facts turn bounds at $p_L$ and $p_U$ into bounds at $p^*$: $Q(p_L) > 1 > Q(p_U)$ places
$p^*$ in $(p_L, p_U)$, and $V(p_U) < V(p^*) < V(p_L)$.

## Lean cross-references (ATLAS at `94ece870`)

- `S.FiniteValuePrior.revenueKnot` and `S.IsLeastConcaveMajorant` are the declared finite-prior
  revenue objects; triangular laws have an atom at the top and a continuous part, so they are
  neither finite priors nor densities in the sense of `S.valueLaw`.

### Companion proofs

[Public proof snapshot](README.md#companion-link-status), 2026-12-06 (UTC):

- [ExAnteRelaxation.Program](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/ExAnteRelaxation/Program.lean) ([PR #19225](https://github.com/facebookresearch/atlas-lean/pull/19225), merged 2026-12-04 as `96bd1ec4`): `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.exAnteValues`. This covers the underlying feasible objective values; not the sharp comparison constant.
- [ExAnteRelaxation.AlaeiRhoCertificate](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/ExAnteRelaxation/AlaeiRhoCertificate.lean) ([PR #19353](https://github.com/facebookresearch/atlas-lean/pull/19353), merged 2026-12-06 as `e2cb2d89`): `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.alaeiRho_mem`, `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.exp_one_lt_alaeiRho`. These prove $2.7183864 < \rho < 2.7183866$ and $e < \rho$ for the same constant (the same formula as §10.1). The bounds are proved independently of the program in §10.4: they use the same two points $p_L$ and $p_U$, but separate partial sums and geometric tail bounds for the logarithm and dilogarithm series with a different number of terms, checked in exact rational arithmetic, and Mathlib’s bound on $e$. They concern the formula, not the journal’s numerical description of it.
- [AlaeiCanonical](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/ExAnteRelaxation/AlaeiCanonical.lean) ([PR #19343](https://github.com/facebookresearch/atlas-lean/pull/19343), merged 2026-12-06 as `ac6c4088`): `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Q_alaeiThreshold`, `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.eq_alaeiThreshold_of_Q`, `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.alaeiRho_eq`. The canonical function satisfies $Q(p^*)=1$. The solution is unique on $(1,\infty)$, and $\rho=1+R(p^*)$.
- [AlaeiLower](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/ExAnteRelaxation/AlaeiLower.lean) ([PR #19342](https://github.com/facebookresearch/atlas-lean/pull/19342), merged 2026-12-06 as `4ddf8759`): `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.exists_feasible_ge`, `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.isLeast_alaeiRho`. Finite triangular-program witnesses have total capacity at most one, revenue at most one at every positive common price, and objective at least $\rho-\varepsilon$ for every $\varepsilon>0$. Thus $\rho$ is the least program factor. This is not yet the transfer to ratios for actual value laws, and it does not assert attainment.

**Merged after the snapshot; linked on `main` at [`b2c84c03`](README.md#companion-link-status):**

- [ExAnteRelaxation.AlaeiLawRatio](https://github.com/facebookresearch/atlas-lean/blob/b2c84c034f2143cee7285ab95bb7097912ed5069/MathlibExt/GameTheory/MechanismDesign/ExAnteRelaxation/AlaeiLawRatio.lean) ([PR #19359](https://github.com/facebookresearch/atlas-lean/pull/19359), merged 2026-12-06 as `b2c84c03`): `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.isLUB_exAnteRevenue_div_anonymousPricingRevenue`, `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.integral_sum_payment_le_alaeiRho_mul_anonymousPricingRevenue_support_of_slices`. Over all finite families of independent regular laws on $[0,\infty)$ with positive AP, where AP is the supremum over common prices of the actual expected receipt, the least upper bound of EAR/AP is $\rho$ (`alaeiRho`, the author-version formula of §10.1). The module does not decide whether the bound is attained. For independent regular laws on $[0,\infty)$, the second theorem bounds the expected total payment of each mechanism it specifies by $\rho\,\mathrm{AP}$. Its hypotheses on the mechanism: measurable ex post feasible allocations; jointly integrable payments with integrable report slices on full-measure carriers; incentive compatibility and individual rationality among carrier reports. The least upper bound above is for EAR/AP, not OPT/AP; by §10.6 the factor $\rho$ is not tight for OPT/AP.
