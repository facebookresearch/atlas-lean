# Unit 7. The ex ante relaxation

[Course guide](README.md) · Previous: [Unit 6. Incentive compatibility, virtual surplus and the optimal auction](unit-06-ic-virtual-surplus-and-the-optimal-auction.md) · Next: [Unit 8. A constructive constant-factor bound for anonymous pricing](unit-08-constructive-ap-bound.md)

## Learning objectives

1. Define the ex ante relaxation EAR and explain why it is an upper bound and not a mechanism.
2. Prove that every single-agent IC, IR mechanism earns at most the price-lottery curve at its ex ante
   sale probability, by comparing its payments with those of a randomization over posted prices.
3. Prove $\mathrm{OPT} \le \mathrm{EAR}$ for independent regular bidders.
4. Distinguish a supremum from a maximum in EAR when a revenue curve has $P(0^+) > 0$.

## Prerequisites

- [Unit 5](unit-05-quantiles-and-revenue-curves.md) (raw and price-lottery curves, regularity, Lemma 5.1), [Unit 6](unit-06-ic-virtual-surplus-and-the-optimal-auction.md) (payment identity (6.1)).

## Notes

### 7.1 Definition

$$\mathrm{EAR}(\mu) = \sup\Big\{\sum_i \bar P_i(q_i) : q_i \in [0,1],\ \sum_i q_i \le 1\Big\},$$

where $\bar P_i$ is the price-lottery curve of bidder $i$ (Unit 5, §5.1), equal to the raw curve
$P_i$ on $(0,1]$ for regular laws. The "solution" offers each bidder $i$ his own price at quantile
$q_i$ independently of the others. A coordinate $q_i = 0$ is the zero allocation and contributes
$\bar P_i(0) = 0$;
JQ's curve value $r_i(0) = \lim_{p\to\infty}p\,\mu_i([p,\infty))$ is a limit of nonzero
allocations and enters EAR only through the supremum (§7.4). It sells at most one item *in expectation*; on some profiles it
sells several. It is a bound, not a mechanism.

### 7.2 One agent

**Lemma 7.1.** Let $\mu$ be a law on $[0,\infty)$ with support $S$ and lower end $\ell = \min S$, and let
$(Q,T)$, with $Q \in [0,1]$, be IC and IR *on $S$*: no type in $S$ gains by reporting another type in
$S$, and every type in $S$ has $U(v) = vQ(v) - T(v) \ge 0$. Nothing is assumed about types or reports
outside $S$. Let $q = \int Q\,d\mu$. Then $\int T\,d\mu \le \bar P(q)$.

This is the obligation Theorem 7.2 needs: interim rules are BIC and interim IR on the support of each
marginal (Unit 1, §1.1). A mechanism that is IC on all of $[0,\infty)$ satisfies it a fortiori.

*Proof.* Define $Q_{\mathrm{ext}}$ on $[0,\infty)$ by $Q_{\mathrm{ext}} = 0$ on $[0,\ell)$, $Q_{\mathrm{ext}} = Q$ on $S$, and,
on each gap $(a,b)$ of $S$ (with $a, b \in S$), $Q_{\mathrm{ext}} = Q(a)$. IC on $S$ makes $Q$ nondecreasing on
$S$ (Unit 6, §6.1), so $Q_{\mathrm{ext}}$ is nondecreasing with values in $[0,1]$. The extension is a
bookkeeping device; no claim is made that it is IC for types outside $S$.

*Step 1: for $s < t$ in $S$, $U(t) - U(s) \ge \int_s^t Q_{\mathrm{ext}}$.* IC of type $t$ against report $s$
gives $U(t) \ge U(s) + (t - s)Q(s)$; chaining over any $s = y_0 < y_1 < \dots < y_m = t$ in $S$ gives
$U(t) - U(s) \ge \sum_j (y_{j+1} - y_j)Q(y_j)$. Given a partition $s = x_0 < \dots < x_K = t$ of mesh
$\delta$, let $y(x) = \max(S \cap [s, x])$ and use the distinct values of $y(x_k)$ as the chain. On a
chain step $[y_j, y_{j+1}]$, $Q_{\mathrm{ext}} = Q(y_j)$ except where $S$ meets $(y_j, y_{j+1}]$, and those
points lie in one partition interval $(x_{k-1}, x_k]$, of length at most $\delta$. Hence
$\int_s^t Q_{\mathrm{ext}} - \sum_j (y_{j+1}-y_j)Q(y_j) \le \delta\,(Q(t) - Q(s)) \le \delta$, and $\delta \to 0$
gives the claim.

*Step 2: the payment bound.* For $v \in S$, Step 1 with $s = \ell$, IR at $\ell$ and $Q_{\mathrm{ext}} = 0$ below
$\ell$ give
$$T(v) = vQ(v) - U(v) \le vQ(v) - U(\ell) - \int_\ell^v Q_{\mathrm{ext}} \le vQ(v) - \int_0^v Q_{\mathrm{ext}}.$$

*Step 3: a price lottery.* Assume first that $\mu$ has no atoms. Let $\lambda$ be the Lebesgue–Stieltjes
measure of the right-continuous version of $Q_{\mathrm{ext}}$, a sub-probability measure on $[0,\infty)$ with
$Q(v) = \lambda([0,v])$ for all $v \in S$ outside a countable, hence $\mu$-null, set. There, integration by
parts turns Step 2 into $T(v) \le \int_{[0,v]} p\,d\lambda(p)$, the expected payment of type $v$ in the
mechanism "draw $p \sim \lambda$, post $p$" (ties buy), whose sale probability to type $v$ is $Q(v)$. By
Tonelli, $\int T\,d\mu \le \int p\,\mu([p,\infty))\,d\lambda(p)$ and $\int \mu([p,\infty))\,d\lambda(p) = q$.
Each point $(\mu([p,\infty)),\ p\,\mu([p,\infty)))$ lies on or below the concave function $\bar P$, and
$\bar P(0) = 0$ (Unit 5, §5.1); placing the missing mass $1 - \lambda([0,\infty))$ at $(0,0)$, Jensen's
inequality gives $\int T\,d\mu \le \bar P(q)$.

With an atom at $c \in S$, $Q(c)$ lies between $\lambda([0,c))$ and $\lambda([0,c])$, and Step 2 reads
$T(c) \le \int_{[0,c)} p\,d\lambda + c\,(Q(c) - \lambda([0,c)))$: the payment of the lottery that posts
price $c$ with mass $Q(c) - \lambda([0,c))$ and a price just above $c$ with the rest of $\lambda(\{c\})$.
A price just above $c$ yields the point $(\mu((c,\infty)),\ c\,\mu((c,\infty)))$, a limit of price points,
which $\bar P$ also dominates because it is continuous on $(0,1)$ and $\bar P(0) = 0$. The Jensen step is
unchanged. $\square$

The example "types $0$ and $1$ only, type 0 gets nothing, type 1 gets the item at price $1/2$" shows why
the extension is not claimed IC: a type $0.8$ outside the support would prefer type 1's item, gaining
$0.3$. The lemma never evaluates such types.

### 7.3 OPT $\le$ EAR

**Theorem 7.2.** For independent bidders, $\mathrm{OPT} \le \mathrm{EAR}$.

*Proof.* Take any BIC, interim IR, ex post feasible mechanism with integrable payments. Let
$q_i = \mathbb{E}[x_i(v)]$. Feasibility gives $\sum_i q_i \le \mathbb{E}[\sum_i x_i] \le 1$. Bidder
$i$'s interim rule $(X_i, T_i)$ is a single-agent IC, IR mechanism with ex ante sale probability
$\int X_i\,d\mu_i = q_i$ (independence: $\mathbb{E}[x_i] = \int X_i\,d\mu_i$). By Lemma 7.1 his
expected payment is at most $\bar P_i(q_i)$. Sum over $i$. $\square$

Regularity is not needed for Theorem 7.2 when $\bar P$ is the price-lottery curve; it is needed to
replace $\bar P$ by the raw $P$, which Units 8 and 10 use.

### 7.4 Sup versus max

Bidder A has value 1 ($P_A(q) = q$), bidder B the equal-revenue law ($P_B(q) = 1$ on $(0,1]$).
For any $q_B > 0$, $P_A(1 - q_B) + P_B(q_B) = 2 - q_B$; the supremum 2 is approached as $q_B \to 0$
and not attained, since $q_B = 0$ is the zero allocation and contributes $\bar P_B(0) = 0$. So
$\mathrm{EAR} = 2$ is a supremum, not a maximum; JQ's curve value $r_B(0) = 1$ is the limit of the
contributions, not a contribution. HR's Example 5.2 (Unit 9) shows $\mathrm{OPT}$ approaches 2 on this
instance, so the bound is tight here as a supremum.

## Boundary examples

1. **Two i.i.d. $U[0,1]$**: $\mathrm{EAR} = 1/2$ at $q_1 = q_2 = 1/2$, while $\mathrm{OPT} = 5/12$.
2. **The relaxed solution is infeasible**: in example 1 the two independent price-$1/2$ offers both
   accept with probability $1/4$.
3. **$P(0^+) > 0$**: §7.4.

## Problems

**7.1 (short).** Compute EAR for two i.i.d. $U[0,1]$ bidders and compare with OPT.

**7.2 (short).** In Problem 7.1, compute the probability that the relaxed solution sells two items.

**7.3 (proof).** Prove Lemma 7.1 for a law with finitely many atoms.

**7.4 (proof).** Prove Theorem 7.2 and identify the line that uses independence.

**7.5 (higher level).** Bidders A (value 1) and B ($\Pr(B \ge x) = 1/x$ on $[1,H]$, atom $1/H$ at $H$).
Compute EAR and show it equals the revenue $2 - 1/H$ of an SPM, so that $\mathrm{OPT} = 2 - 1/H$.

## Worked solutions

**7.1.** Maximize $q_1(1-q_1) + q_2(1-q_2)$ subject to $q_1 + q_2 \le 1$. The unconstrained
maximizer $(1/2, 1/2)$ is feasible, value $1/2$. $\mathrm{OPT} = 5/12 < 1/2$ (Unit 6, Problem 6.4).

**7.2.** Both values at least $1/2$: probability $1/4$.

**7.3.** In §7.2: at each atom $c$ the allocation $Q(c)$ lies between the left and right limits of
$Q$, and the fraction of $\lambda(\{c\})$ posted exactly at $c$ is chosen so that type $c$ buys with
probability $Q(c)$; the rest is posted just above $c$.

**7.4.** In §7.3; independence is used in $\mathbb{E}[x_i] = \int X_i\,d\mu_i$ and in reading
$(X_i,T_i)$ as an IC mechanism against the marginal $\mu_i$.

**7.5.** $P_A(q) = q$. For B, $v(q) = 1/q$ for $q \in [1/H, 1]$ and $v(q) = H$ for $q \le 1/H$, so
$P_B(q) = 1$ on $[1/H, 1]$ and $Hq$ on $[0, 1/H]$. EAR maximizes $q_A + P_B(q_B)$ with
$q_A + q_B \le 1$; for $q_B \ge 1/H$ the value is $(1 - q_B) + 1$, best at $q_B = 1/H$:
$2 - 1/H$; for $q_B < 1/H$ it is $(1 - q_B) + Hq_B$, increasing in $q_B$. So $\mathrm{EAR} = 2 - 1/H$.
The SPM "offer $H$ to B, then 1 to A" earns $H \cdot \tfrac1H + 1 \cdot (1 - \tfrac1H) = 2 - \tfrac1H$.
Hence $2 - 1/H \le \mathrm{OPT} \le \mathrm{EAR} = 2 - 1/H$.

## Lean cross-references (ATLAS at `94ece870`)

- `S.IsIncentiveCompatibleOn.allocation_monotoneOn` and `S.IsIncentiveCompatibleOn.payment_formula`
  (compact intervals) are the single-agent inputs to Lemma 7.1.
- `S.IsLeastConcaveMajorant` is the concave majorant of a finite prior's curve, the finite-prior
  form of $\bar P$.

### Companion proofs

The following links identify exact source revisions. Each item gives the status of its pull
request on 2026-12-05 ([link status](README.md#companion-link-status)); an open pull request is linked at a specific revision, not as evidence that its results have
landed. Read each theorem with its stated hypotheses.

- [ExAnteRelaxation.Program](https://github.com/facebookresearch/atlas-lean/blob/dba722428ed5e446c35b5882e245a6f97d03cb72/MathlibExt/GameTheory/MechanismDesign/ExAnteRelaxation/Program.lean) ([PR #19225](https://github.com/facebookresearch/atlas-lean/pull/19225), merged into `main` on 2026-12-04 as commit `96bd1ec4`; the link is the course snapshot of `main`): `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.exAnteRevenue`, `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.exists_eq_exAnteRevenue`, `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.exAnteRevenue_uniformTwo`. This covers the actual feasible simplex. `exAnteRevenue` is the supremum in the real numbers, so with the curves $\bar P_i$ it equals EAR of §7.1 when the feasible objective values are bounded above, for example when each curve is bounded above on $[0,1]$. If they are unbounded, the Lean definition is 0 by the convention for real suprema, not an infinite optimum. The second theorem attains the supremum at a feasible point when every curve is continuous on $[0,1]$; the third computes the value $1/2$ of the two-uniform example.
- [ExAnteRelaxation.Auction](https://github.com/facebookresearch/atlas-lean/blob/eb360f68dc6fcd2ad32f2e1831af004e35cd3078/MathlibExt/GameTheory/MechanismDesign/ExAnteRelaxation/Auction.lean) ([PR #19229](https://github.com/facebookresearch/atlas-lean/pull/19229), open on 2026-12-05): `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.integral_sum_payment_le_exAnteRevenue_of_regular`. This covers single-item capacity, IC of the interim rules, and nonnegative lowest-type rents in the smooth model.
- [ExAnteRelaxation.SupportEnvelope](https://github.com/facebookresearch/atlas-lean/blob/0066986442dcfc34ef03b306a78c229919ccf8bb/MathlibExt/GameTheory/MechanismDesign/ExAnteRelaxation/SupportEnvelope.lean) ([PR #19298](https://github.com/facebookresearch/atlas-lean/pull/19298), open on 2026-12-05): `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.integral_payment_le_of_concave_support`, `MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.integral_sum_payment_le_exAnteRevenue_support`. This covers the support-only interim menu and the bound on expected payments; the ex-post mechanism is unchanged.
