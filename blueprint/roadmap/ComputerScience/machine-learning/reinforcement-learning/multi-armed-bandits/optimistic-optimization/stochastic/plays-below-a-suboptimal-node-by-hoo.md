# Plays below a suboptimal node by HOO

Let $\nu_1 > 0$ and $\rho \in (0, 1)$ be real numbers, let $(P_{h,i})$ be a
[tree of coverings](trees-of-coverings/tree-of-coverings.md) of a measurable space $\mathcal X$ and $\ell$ a
[dissimilarity](dissimilarity.md) such that, for some $\nu_2 > 0$, the regions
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

- *The assumptions.* The source states the lemma "Under Assumptions A1 and A2" (Lemma 17, p. 1681), which read:
  "Given the parameters of HOO, that is, the real numbers $\nu_1 > 0$ and $\rho \in (0, 1)$ and the tree of coverings
  $(\mathcal P_{h,i})$, there exists a dissimilarity function $\ell$ such that the following two assumptions are
  satisfied. A1. There exists $\nu_2 > 0$ such that for all integers $h \ge 0$, (a) $\mathrm{diam}(\mathcal P_{h,i}) \le
  \nu_1 \rho^h$ for all $i = 1, \dots, 2^h$; (b) for all $i = 1, \dots, 2^h$, there exists $x^\circ_{h,i} \in
  \mathcal P_{h,i}$ such that $\mathcal B_{h,i} \stackrel{\mathrm{def}}{=} \mathcal B(x^\circ_{h,i}, \nu_2 \rho^h)
  \subset \mathcal P_{h,i}$; (c) $\mathcal B_{h,i} \cap \mathcal B_{h,j} = \emptyset$ for all
  $1 \le i < j \le 2^h$. A2. The mean-payoff function $f$ satisfies that for all $x, y \in \mathcal X$,
  $f^* - f(y) \le f^* - f(x) + \max\{f^* - f(x), \ell(x, y)\}$. (4)" (Section 4.1, pp. 1665–1666). A1 is the
  geometric shrinking of the regions and A2 the weak Lipschitz property of $f$.

## Proof

If $n = 1$ the bound holds as $T_{h,i}(1) \le 1$. Let $n \ge 2$. Fix a path $(0, 1) = (0, i^*_0), (1, i^*_1), \dots$ of
nodes with $\Delta_{s, i^*_s} = 0$, each a child of the previous one; it exists, since the region of a node is the union
of those of its children. Let $k < h$ be the largest depth with $(k, i^*_k)$ an ancestor of $(h, i)$; then
$(h, i)$ is not on the path.

*Concentration below a node.* For a node $(g, j)$ and $u \ge 1$, let $\tau_1 < \tau_2 < \dots$ be the rounds in which
HOO plays a descendant of $(g, j)$ ($\tau_m = \infty$ if there are fewer than $m$). Whether round $s$ is one of them is
determined by the past, as the node played is. Let $c_s$ be the indicator that round $s$ is one of
$\tau_1, \dots, \tau_u$ and $D_s = c_s (Y_s - f(X_s))$. Hoeffding's lemma in centred exponential form, applied to the
probability measure $\nu_{X_s}$, the conditional law of $Y_s$ given the past and $X_s$, and the reward $y \in [0, 1]$
(so $C = 1$ and $\int y \, d\nu_{X_s}(y) = f(X_s)$), with its real parameter equal to $-\lambda$, gives
$\mathbb E[e^{\lambda D_s} \mid H_{s-1}, X_s] \le e^{\lambda^2 c_s/8}$ for every real $\lambda$. By induction on the
rounds, $\mathbb E[\exp(\sum_{s \le t} (\lambda D_s - \lambda^2 c_s/8))] \le 1$; as $\sum_s c_s \le u$, Markov's
inequality with $\lambda = 4a/u$ gives, for $a \ge 0$ and $t \le n$,
$\mathbb P\big(\tau_u \le t, \ \sum_{m \le u} (Y_{\tau_m} - f(X_{\tau_m})) \ge a\big) \le e^{-2a^2/u}$, and the same
with $f(X_{\tau_m}) - Y_{\tau_m}$; this is the argument of the source (optional skipping and the Hoeffding–Azuma
inequality).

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
   $T_{h,i}(t - 1) \ge 1$, the path of round $t$ passes through the child $(k + 1, i')$ of $(k, i^*_k)$ above $(h, i)$
   instead of $(k + 1, i^*_{k+1})$, and the B-values do not decrease along the path, so
   $B_{k+1, i^*_{k+1}}(t - 1) \le B_{h,i}(t - 1) \le U_{h,i}(t - 1)$. As $B_{s, i^*_s}(t-1) \le f^*$ implies
   $U_{s, i^*_s}(t - 1) \le f^*$ or $B_{s+1, i^*_{s+1}}(t - 1) \le f^*$, and the node $(t, i^*_t)$ is outside
   $\mathcal T_{t-1}$ (a node of depth $t$ in $\mathcal T_{t-1}$ would come with its $t$ ancestors, by
   [the parents lemma](hierarchical-optimistic-optimization/parents-of-the-nodes-played-by-hoo.md), while
   $\mathcal T_{t-1}$ has at most $t$ nodes), either $U_{h,i}(t-1) > f^*$ or $U_{s, i^*_s}(t - 1) \le f^*$ for some
   $k + 1 \le s \le t - 1$.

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
  (pp. 1665–1666), and Appendix A.1, Lemmas 14–17 (pp. 1678–1681). The B- and U-values
  used to choose the node of round $t$ are those at the end of round $t - 1$; the lemmas write them at time $t$.

## Depends on

- [Tree of coverings](trees-of-coverings/tree-of-coverings.md)
- [Descendants of a node in a tree of coverings](trees-of-coverings/descendants-of-a-node.md)
- [Dissimilarity](dissimilarity.md)
- [Geometrically shrinking regions](geometrically-shrinking-regions.md)
- [Geometrically shrinking regions are nonempty](geometrically-shrinking-regions-are-nonempty.md)
- [Weakly Lipschitz function](weakly-lipschitz-function.md)
- [Noisy evaluations](noisy-evaluations.md)
- [Mean-payoff function](mean-payoff-function.md)
- [Best mean payoff](best-mean-payoff.md)
- [Interaction of a strategy with noisy evaluations](strategies-and-interaction/interaction.md)
- [Hierarchical optimistic optimization (HOO)](hierarchical-optimistic-optimization/hoo.md)
- [Number of plays below a node](hierarchical-optimistic-optimization/number-of-plays-below-a-node.md)
- [HOO is a strategy](hierarchical-optimistic-optimization/hoo-is-a-strategy.md)
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Regions of small suboptimality](regions-of-small-suboptimality.md)
- [U-value of a node](hierarchical-optimistic-optimization/u-value-of-a-node.md)
- [Average reward below a node](hierarchical-optimistic-optimization/average-reward-below-a-node.md)
- [B-value of a node](hierarchical-optimistic-optimization/b-value-of-a-node.md)
- [The B-values do not decrease along the path of HOO](hierarchical-optimistic-optimization/b-values-along-the-path-of-hoo.md)
- [The tree of HOO contains the parent of each of its nodes](hierarchical-optimistic-optimization/parents-of-the-nodes-played-by-hoo.md)
- [The region of a descendant lies in the region of the node](trees-of-coverings/regions-of-descendants.md)
- [Descendants of a node through its children](trees-of-coverings/descendants-through-children.md)
- [Conditional law of a reward in the interaction](strategies-and-interaction/conditional-law-of-a-reward.md)
- [The mean-payoff function is measurable with values in the unit interval](mean-payoff-function-is-measurable.md)
- [Hoeffding's lemma in centred exponential form](../../../../../../ComputerScience/machine-learning/generalization-bounds-and-concentration/pac-bayes-bounds/integral-exp-mul-sub-le.md)
- [Markov's inequality](../../../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Additivity of the integral of integrable functions](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Monotonicity of the integral of integrable functions](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Countable subadditivity of a measure](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Sum over a finite set](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Sum over the empty range](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-zero.md)
- [Last term of a sum over a range](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md)
- [Termwise comparison of finite sums](../../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Every nonempty set of natural numbers has a least element](../../../../../../Order/ordered-sets/well-ordering-naturals.md)
