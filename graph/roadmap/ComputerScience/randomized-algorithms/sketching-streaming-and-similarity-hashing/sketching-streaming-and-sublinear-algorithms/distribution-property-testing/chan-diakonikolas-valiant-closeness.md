# Chan–Diakonikolas–Valiant–Valiant: optimal closeness testing

Chan, Diakonikolas, Valiant and Valiant showed that testing equality versus $\ell_1$ distance at least $\varepsilon$ of two distributions on $n$ elements takes $O(\max(n^{2/3}\varepsilon^{-4/3}, n^{1/2}\varepsilon^{-2}))$ samples for every $\varepsilon \gt 0$, a bound that is tight for $n \ge n_0$ and $0 \lt \varepsilon \le \varepsilon_0$.

**Theorem (Chan, Diakonikolas, Valiant and Valiant, 2014).** For distributions $p, q$ on $[n]$ write $\|p - q\|_1 = \sum_{i} |p_i - q_i| = 2\, d_{\mathrm{TV}}(p, q)$, so $0 \le \|p - q\|_1 \le 2$. (a) (Theorem 1 and Proposition 3.) There are absolute constants $C, C' \gt 0$, with $C'$ sufficiently large relative to $C$, such that for all $n \ge 1$ and $\varepsilon \gt 0$: given $\mathrm{Poi}(N)$ independent samples from each of two unknown distributions $p, q$ on $[n]$, where $N \ge C' \max\{n^{2/3}\varepsilon^{-4/3},\, n^{1/2}\varepsilon^{-2}\}$, the test that computes $Z$ below and outputs "equal" if and only if $Z \le C\sqrt{\min(n, N)}$ accepts with probability at least $2/3$ if $p = q$ and rejects with probability at least $2/3$ if $\|p - q\|_1 \ge \varepsilon$. A fixed budget of $O(N)$ samples from each distribution suffices as well, by drawing the Poisson number of samples from a larger fixed sample. (b) (Proposition 9.) There is an absolute constant $\varepsilon_0 \in (0, 1]$ such that, if $4^{3/4} n^{-1/4} \le \varepsilon \le \varepsilon_0$, every tester that takes $\mathrm{Poi}(k)$ samples from each distribution and achieves these guarantees needs $k = \Omega(n^{2/3}\varepsilon^{-4/3})$. (c) Every closeness tester is in particular a uniformity tester (take $q$ uniform), so the uniformity lower bound $\Omega(n^{1/2}\varepsilon^{-2})$, in the regime where it is proved, also applies. The restriction to small $\varepsilon$ in (b) is necessary: at $\varepsilon = 2$ the alternatives have disjoint supports, and $O(\sqrt n)$ Poissonized samples from each side suffice by rejecting exactly when no element appears in both samples, since disjoint supports never produce such a common element, while under $p = q$ the events that element $i$ appears in both samples are independent with probabilities $a_i = (1 - e^{-N p_i})^2$, so either some $N p_i \ge 2$ and $a_i \ge (1 - e^{-2})^2 \gt 2/3$, or all $N p_i \lt 2$ and $\sum_i a_i \ge c \sum_i (N p_i)^2 \ge c N^2/n$ for an absolute $c \gt 0$, which makes the probability $\prod_i (1 - a_i) \le e^{-\sum_i a_i}$ of no common element at most $1/3$ once $N$ is a large constant times $\sqrt n$. Since the two terms cross at $\varepsilon = \Theta(n^{-1/4})$, (b) and (c) together give the lower bound $\Omega(\max\{n^{2/3}\varepsilon^{-4/3}, n^{1/2}\varepsilon^{-2}\})$ for all $n \ge n_0$ and $\varepsilon \in (0, \varepsilon_0]$, for suitable absolute constants $n_0$ and $\varepsilon_0$; the lower bound is about the maximum of the two terms, each term being a lower bound in its own range. For $n = 1$ there is only one distribution, no pair is $\varepsilon$-far, and zero samples suffice; the lower bounds concern $n \ge n_0 \ge 2$ only (and (b) is vacuous for $n \le 2$).

## Expansion

With Poissonized counts $X_i, Y_i$ of element $i$ in the two samples (independent Poisson variables with means $N p_i$ and $N q_i$), the statistic is

$$
Z = \sum_{i \,:\, X_i + Y_i \gt 0} \frac{(X_i - Y_i)^2 - X_i - Y_i}{X_i + Y_i}.
$$

Each term has expectation zero when $p_i = q_i$; under the null the variance of $Z$ is $O(\min(n, N))$, since each term has variance $O(1)$ and only elements that are observed contribute. Under $\|p - q\|_1 \ge \varepsilon$ and the sample bound, the expectation of $Z$ exceeds a large multiple of $\sqrt{\min(n, N)}$ in both regimes $N \le n$ and $N \gt n$, as compared in the proof of Proposition 3. A variance bound for the alternative, handled separately for elements seen rarely and for elements where the difference is concentrated, and Chebyshev's inequality give the error probability $O(1/C^2)$. The threshold must scale with $\sqrt{\min(n, N)}$ rather than $\sqrt N$. With $n = 2$, $q = (1/2, 1/2)$, $p = (1/2 + \varepsilon/2, 1/2 - \varepsilon/2)$ and $N = K\varepsilon^{-2}$, one has $\mathbb{E}[Z] \le N \sum_i (p_i - q_i)^2/(p_i + q_i) = O(K)$ and $Z \ge -2$, so $\Pr[Z \gt C\sqrt N] \le (\mathbb{E}[Z] + 2)/(C\sqrt N + 2)$. With $K$ fixed, this tends to $0$ as $\varepsilon \to 0$ (at fixed $\varepsilon$ and $N \to \infty$ it instead tends to $1$, since $Z/N$ converges to a positive limit). For the corrected cutoff $C\sqrt 2$, a sufficiently large fixed $K$ makes $Z$ exceed it with probability at least $2/3$. The algorithm box of the source prints the cutoff $C\sqrt N$. The lower bound (b) uses a pair of distribution pairs built from heavy elements of mass $\varepsilon^{4/3} n^{-2/3}$ and light elements of mass $4\varepsilon/n$, shown indistinguishable with $\mathrm{Poi}(k)$ samples by Valiant's moment-matching criterion; the heavy mass is at least the light mass when $\varepsilon\ge 4^3/n$, which follows from $\varepsilon \ge 4^{3/4} n^{-1/4}$ for sufficiently large $n$.

Key unstated prerequisites needed before this node is ready for formalization:

- The $\ell_1$ and total variation distances between distributions on $[n]$ and the conversion $d_{\mathrm{TV}} = \|\cdot\|_1/2$.
- Poissonization of sample counts and the conversion between Poisson and fixed sample budgets.
- Mean and variance computations for the normalized collision statistic $Z$.
- Valiant's moment-matching criterion for indistinguishability of pairs of distributions with Poissonized samples, and the uniformity testing lower bound.

## Depends on

- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Mean and variance of collision and cross-collision counts](../../../../../Probability/foundations/collisions-and-coupon-collection/collision-statistics-of-iid-samples/collision-count-moments.md)
- [Paninski: $\Theta(\sqrt{n}/\varepsilon^2)$ samples for uniformity testing](paninski-uniformity-testing.md)

## Sources

- S.-O. Chan, I. Diakonikolas, P. Valiant and G. Valiant, “Optimal Algorithms for Testing Closeness of Discrete Distributions”, *Proceedings of the Twenty-Fifth Annual ACM-SIAM Symposium on Discrete Algorithms* (2014), 1193–1203, [doi:10.1137/1.9781611973402.88](https://doi.org/10.1137/1.9781611973402.88) (Theorem 1 with Proposition 3 for the tester, whose proof compares the mean of $Z$ with the scale $\sqrt{\min(n, N)}$ in the regimes $N \le n$ and $N \gt n$, although the algorithm box prints the cutoff $C\sqrt N$; Proposition 9 for the $\Omega(n^{2/3}\varepsilon^{-4/3})$ lower bound for $4^{3/4} n^{-1/4} \le \varepsilon \le \varepsilon_0$, and the reduction from uniformity testing for the $\Omega(n^{1/2}\varepsilon^{-2})$ term).
