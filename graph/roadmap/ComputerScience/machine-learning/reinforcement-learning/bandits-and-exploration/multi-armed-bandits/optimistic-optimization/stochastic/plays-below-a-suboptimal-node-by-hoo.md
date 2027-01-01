# Plays below a suboptimal node by HOO

Let $\nu_1, \rho \in \mathbb{R}$, let $(P_{h,i})$ be a
[tree of coverings](trees-of-coverings/tree-of-coverings.md) of a measurable space $\mathcal X$ and $\ell$ a
[dissimilarity](dissimilarity.md) such that, for some $\nu_2 \in \mathbb{R}$ (Bubeck, Munos, Stoltz, and Szepesvári assume $\nu_1 > 0$, $\rho \in (0, 1)$, and $\nu_2 > 0$; the statement for arbitrary real $\nu_1, \rho, \nu_2$ is derived here), the regions
[shrink geometrically](geometrically-shrinking-regions.md) with constants $\nu_1$, $\rho$, $\nu_2$, and let the
mean-payoff function $f$ of a Markov kernel from $\mathcal X$ to $[0, 1]$ be
[weakly Lipschitz](weakly-lipschitz-function.md) with respect to $\ell$, with $f^* = \sup_{\mathcal X} f$. Consider a
run of [HOO](hierarchical-optimistic-optimization/hoo.md) with parameters $\nu_1$ and $\rho$, and let
$\Delta_{h,i} = f^* - \sup_{P_{h,i}} f$. For every node $(h, i)$ with $\Delta_{h,i} > \nu_1 \rho^h$ and every
$n \ge 1$, the expected number of rounds $t \le n$ in which HOO plays a descendant of $(h, i)$ satisfies

$$
\mathbb E[T_{h,i}(n)] \le \frac{8 \log n}{(\Delta_{h,i} - \nu_1 \rho^h)^2} + 4.
$$

## Remarks

- *The source.* Bubeck, Munos, Stoltz and Szepesvári's Lemma 17 (p. 1681) assumes A1 and A2 and bounds the expected
  number of plays of every suboptimal node $(h, i)$ whose gap exceeds $\nu_1 \rho^h$: whenever $\Delta_{h,i} > \nu_1
  \rho^h$ and $n \ge 1$, $\mathbb E[T_{h,i}(n)] \le \frac{8 \ln n}{(\Delta_{h,i} - \nu_1 \rho^h)^2} + 4$.
- *The assumptions.* Section 4.1 (pp. 1665–1666) fixes HOO's parameters, reals $\nu_1 > 0$ and $\rho \in (0, 1)$
  and a tree of coverings $(\mathcal P_{h,i})$, and asks for a dissimilarity $\ell$ meeting two conditions. Under A1
  some $\nu_2 > 0$ makes, at every depth $h \ge 0$, (a) $\mathrm{diam}(\mathcal P_{h,i}) \le \nu_1 \rho^h$ for each $i =
  1, \dots, 2^h$; (b) each $\mathcal P_{h,i}$ contain a point $x^\circ_{h,i}$ with
  $\mathcal B_{h,i} \stackrel{\mathrm{def}}{=} \mathcal B(x^\circ_{h,i}, \nu_2 \rho^h) \subset \mathcal P_{h,i}$; and (c)
  $\mathcal B_{h,i} \cap \mathcal B_{h,j} = \emptyset$ whenever $1 \le i < j \le 2^h$. Under A2 the mean-payoff function
  obeys their inequality (4), $f^* - f(y) \le f^* - f(x) + \max\{f^* - f(x), \ell(x, y)\}$ for all $x, y \in
  \mathcal X$. A1 is the geometric shrinking of the regions and A2 the weak Lipschitz property of $f$.
- *The run.* The run is the source's, with random tie-breaking: at each tie Algorithm 1 draws $Z \sim \mathrm{Ber}(0.5)$,
  a coin that picks one child at random, and moves to $(h + 1, 2i - Z)$ (lines 10–11, p. 1662). It is the
  [run of HOO with random tie-breaking](coin-run.md), with the parameters $\nu_1$ and $\rho$, any point kernels and the
  noisy evaluations given by the Markov kernel: fair coins are drawn in advance, one for each round $t \le n$ and each
  node of depth less than $n$, and, given the coins, the history follows the interaction of the noisy evaluations with
  HOO with the tie-breaking rules given by the coins. $T_{h,i}(n)$ is the number of plays below $(h, i)$ among the nodes
  that HOO plays in the first $n$ rounds with the coins and the history.
- *Given tie-breaking rules.* The bound also holds, for all real constants $\nu_1$, $\rho$ and $\nu_2$, for the run of
  HOO with any tie-breaking rules given in advance, one for each round (the bound on
  [plays below a suboptimal node by HOO with given tie-breaking rules](../../integral-count-le.md)); the statement
  follows by averaging that bound over the coins. A run with given tie-breaking rules has, in general, another law than
  the run with random tie-breaking: in round 1, it plays each child of the root surely or never.
- *The proof and the source.* The source proves the lemma from its Lemmas 14, 15 and 16 (pp. 1678–1681). The proof
  below fixes the coins first, so that the node played in each round is determined by the earlier rewards; with random
  tie-breaking, the node of round 1 is not determined by the empty history. The B- and U-values that choose the node of
  round $t$ are those at the end of round $t - 1$; the source writes them at time $t$, and this is corrected below. The
  source's Lemma 16 bounds the probability that $U_{h,i}(t) > f^*$ and $T_{h,i}(t) > u$, with a union bound over the
  values $u + 1, \dots, t$ of $T_{h,i}(t)$. The values at the end of round $t$ need the larger event with
  $T_{h,i}(t) \ge u$; the proof below bounds it, a strengthening of the source's Lemma 16, with a union bound over
  $u, \dots, t$, which has at most $t$ terms as $u \ge 1$, so the bound $t n^{-4}$ is unchanged. For $n = 1$, the
  source's $u = \lceil 8 \ln n / (\Delta_{h,i} - \nu_1 \rho^h)^2 \rceil$ is $0$, outside its Lemma 16, which asks
  $u \ge 1$; the bound holds there as there is at most one play, and this case is treated apart. For the concentration
  of the rewards, the source uses optional skipping and the Hoeffding–Azuma inequality, and the proof below a direct
  exponential bound.
- *Conventions.* $\rho^h$ is a real power and $\log$ is the natural logarithm.

## Proof

Fix the coins. Then the tie-breaking rule of each round is fixed, and, given the coins, the history follows the
interaction of the noisy evaluations with HOO with these rules; the node played in each round is determined by the
earlier rewards. The proof below bounds $\mathbb E[T_{h,i}(n)]$ for this run, with fixed tie-breaking rules, which is
the bound on [plays below a suboptimal node by HOO with given tie-breaking rules](../../integral-count-le.md); as the
bound does not depend on the rules, it holds for every outcome of the coins, and averaging over the coins gives the
statement. The proof does not use $\nu_1 > 0$, $\rho \in (0, 1)$ or $\nu_2 > 0$.

If $n = 1$ the bound holds as $T_{h,i}(1) \le 1$. Let $n \ge 2$. Fix a path $(0, 1) = (0, i^*_0), (1, i^*_1), \dots$ of
nodes with $\Delta_{s, i^*_s} = 0$, each a child of the previous one; it exists, since the region of a node is the union
of those of its children. As the regions are
[nonempty](geometrically-shrinking-regions-are-nonempty.md), $\nu_1 \rho^h \ge \ell(x, x) = 0$ for a point
$x \in P_{h,i}$, so $\Delta_{h,i} > 0$ and $(h, i)$ is not on the path. Let $k < h$ be the largest depth with
$(k, i^*_k)$ an ancestor of $(h, i)$.

*Concentration below a node.* For a node $(g, j)$ and $u \ge 1$, let $\tau_1 < \tau_2 < \dots$ be the rounds in which
HOO plays a descendant of $(g, j)$ ($\tau_m = \infty$ if there are fewer than $m$). Whether round $s$ is one of them is
determined by the past, as the node played is. Let $c_s$ be the indicator that round $s$ is one of
$\tau_1, \dots, \tau_u$ and $D_s = c_s (Y_s - f(X_s))$. In the construction of the interaction, $Y_s$ is drawn from
the probability measure $\nu_{X_s}$ given the past and $X_s$, and $c_s$ is determined by the past. Hoeffding's lemma in
centred exponential form, applied to $\nu_{X_s}$ and the reward $y \in [0, 1]$ (so $C = 1$ and
$\int y \, d\nu_{X_s}(y) = f(X_s)$), with its real parameter equal to $-\lambda$, gives
$\int e^{\lambda c_s (y - f(X_s)) - \lambda^2 c_s/8} \, d\nu_{X_s}(y) \le 1$ for every real $\lambda$. Integrating
the reward of each round first, by induction on the rounds,
$\mathbb E[\exp(\sum_{s \le t} (\lambda D_s - \lambda^2 c_s/8))] \le 1$; as $\sum_s c_s \le u$, Markov's inequality
with $\lambda = 4a/u$ gives, for $a \ge 0$ and $t \le n$,
$\mathbb P\big(\tau_u \le t, \ \sum_{m \le u} (Y_{\tau_m} - f(X_{\tau_m})) \ge a\big) \le e^{-2a^2/u}$, and the same
with $f(X_{\tau_m}) - Y_{\tau_m}$.

1. *Optimal nodes are rarely underestimated.* For $s \ge 0$ and $1 \le t \le n$,
   $\mathbb P(U_{s, i^*_s}(t) \le f^*) \le t^{-3}$. Indeed, $f(x) \ge f^* - \nu_1\rho^s$ on $P_{s, i^*_s}$ by the bound
   on [regions of small suboptimality](regions-of-small-suboptimality.md) with $c = 0$, so $U_{s,i^*_s}(t) \le f^*$ and
   $T_{s,i^*_s}(t) = u \ge 1$ imply that the rounds in which a descendant of $(s, i^*_s)$ is played have
   $\sum_{m \le u} (f(X_{\tau_m}) - Y_{\tau_m}) \ge (2u \log t)^{1/2}$. The concentration below $(s, i^*_s)$ with
   $a = (2u\log t)^{1/2}$, so that $e^{-2a^2/u} = t^{-4}$, summed over $1 \le u \le t$, gives $t \cdot t^{-4}$.
2. *Poor nodes are rarely overestimated once played often.* For $1 \le t \le n$ and an integer
   $u \ge 8\log n/(\Delta_{h,i} - \nu_1\rho^h)^2$,
   $\mathbb P(U_{h,i}(t) > f^* \text{ and } T_{h,i}(t) \ge u) \le t n^{-4}$. Indeed,
   $(2\log t/T_{h,i}(t))^{1/2} + \nu_1\rho^h \le (\Delta_{h,i} + \nu_1\rho^h)/2$ when $T_{h,i}(t) \ge u$, and every
   point played below $(h, i)$ lies in $P_{h,i}$, where $f \le f^* - \Delta_{h,i}$; so the event implies that the first
   $u' = T_{h,i}(t) \ge u$ rewards below $(h, i)$ exceed their means by at least $u'(\Delta_{h,i} - \nu_1\rho^h)/2$ in
   sum. The concentration below $(h, i)$ with $a = u'(\Delta_{h,i} - \nu_1\rho^h)/2$ bounds each of these events by
   $\exp(-u'(\Delta_{h,i} - \nu_1\rho^h)^2/2) \le n^{-4}$, as $u' \ge u$, and summing over $u \le u' \le t$ gives at
   most $t n^{-4}$.
3. *A play below $(h, i)$ needs one of these two events.* If round $t$ plays a descendant of $(h, i)$ and
   $T_{h,i}(t - 1) \ge 1$, then $(h, i) \in \mathcal T_{t-1}$, as an ancestor of a node played, by
   [the parents lemma](hierarchical-optimistic-optimization/parents-of-the-nodes-played-by-hoo.md). The path of round
   $t$ passes through the child $(k + 1, i')$ of $(k, i^*_k)$ above $(h, i)$ instead of $(k + 1, i^*_{k+1})$, and the
   B-values do not decrease along the path, so $B_{k+1, i^*_{k+1}}(t - 1) \le B_{h,i}(t - 1) \le U_{h,i}(t - 1)$.
   Suppose $U_{h,i}(t-1) \le f^*$. As $B_{s, i^*_s}(t-1) \le f^*$ implies $U_{s, i^*_s}(t - 1) \le f^*$ or
   $B_{s+1, i^*_{s+1}}(t - 1) \le f^*$, and the B-values are $+\infty$ outside the finite set $\mathcal T_{t-1}$,
   some $s \ge k + 1$ has $U_{s, i^*_s}(t - 1) \le f^*$. This U-value is finite, so some round $r \le t - 1$ played a
   descendant of $(s, i^*_s)$; as the node played in round $r$ has depth at most $r$, $s \le t - 1$. So either
   $U_{h,i}(t-1) > f^*$ or $U_{s, i^*_s}(t - 1) \le f^*$ for some $k + 1 \le s \le t - 1$.

Let $u$ be the least integer with $u \ge 8\log n/(\Delta_{h,i} - \nu_1\rho^h)^2$; then $u \ge 1$ and
$u \le 8\log n/(\Delta_{h,i} - \nu_1\rho^h)^2 + 1$. At most $u$ of the rounds playing below $(h, i)$
have $T_{h,i}(t - 1) < u$, so, by 3, 2 and 1 applied at time $t - 1 \ge u$,

$$
\mathbb E[T_{h,i}(n)] \le u + \sum_{t = u + 1}^{n} \Big((t - 1) n^{-4} + (t - 1)(t - 1)^{-3}\Big)
  \le \frac{8\log n}{(\Delta_{h,i} - \nu_1\rho^h)^2} + 1 + \frac{1}{n^2} + 2,
$$

using $\sum_{m=1}^{N} m^{-2} \le 2 - 1/N < 2$, by induction on $N$ (as $1/(N+1)^2 \le 1/N - 1/(N + 1)$). This is at
most the stated bound. The powers $1/2$ and $\rho^h$ are read as real powers.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12
  (2011), 1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 4.1, Assumptions A1 and A2
  (pp. 1665–1666), Section 3, Algorithm 1 (p. 1662), and Appendix A.1, Lemmas 14–17 (pp. 1678–1681).
