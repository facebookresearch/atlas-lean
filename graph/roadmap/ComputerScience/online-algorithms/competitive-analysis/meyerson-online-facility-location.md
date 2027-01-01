# Meyerson: randomized online facility location

Meyerson gave a randomized online algorithm for facility location with uniform opening cost $f$: each arriving demand opens a facility at itself with probability equal to the distance to the nearest open facility divided by the opening cost, capped at one (the first demand opens for sure). It is $O(\log n)$-competitive for every fixed arrival order and $O(1)$-competitive in random order.

**Theorem (Meyerson, 2001).** Let $(X, d)$ be a metric space and $f > 0$ the uniform facility opening cost. Demand points $x_1, \dots, x_n \in X$, $n \ge 1$, arrive one at a time. Meyerson's algorithm maintains a set $F$ of open facilities, initially empty. When $x_t$ arrives, let $\delta = d(x_t, F)$ (with $\delta = +\infty$ if $F = \emptyset$); with probability $\min\{\delta/f, 1\}$ it opens a facility at $x_t$ (paying $f$) and assigns $x_t$ to it at distance $0$, and otherwise it assigns $x_t$ irrevocably to a nearest open facility, paying $\delta$. In particular the first demand always opens a facility. Let

$$
\mathrm{OPT} = \inf\Bigl\{ f\,|F^\ast| + \sum_{t=1}^n d(x_t, F^\ast) : F^\ast \subseteq X \text{ finite and nonempty} \Bigr\}
$$

be the offline optimum (an infimum, since on an infinite space it need not be attained). There is an absolute constant $C$ such that: (a) for every sequence $x_1, \dots, x_n$ fixed in advance, independently of the algorithm's coins (an oblivious adversary), the expected total cost is at most $C \log_2(n + 1) \cdot \mathrm{OPT}$; and (b) if the same multiset of demands arrives in a uniformly random order, independent of the coins, the expected total cost, over both the order and the coins, is at most $C \cdot \mathrm{OPT}$.

## Expansion

Since every solution opens at least one facility, $\mathrm{OPT} \ge f \gt 0$, and a solution of cost at most $2\,\mathrm{OPT}$ exists. Fix a near-optimal finite solution $F^\ast$ with cost at most $2\,\mathrm{OPT}$ and partition the demands into clusters according to their nearest facility $c \in F^\ast$; only nonempty clusters are considered. Let $A_c$ be the total optimal assignment cost of the nonempty cluster of $c$ and $a_c = A_c / |\text{cluster}|$ its average, which is defined because the cluster is nonempty. The analysis bounds, cluster by cluster, the expected opening plus assignment cost paid by the demands of that cluster, by conditioning on the algorithm's state when each demand arrives. A demand at distance $\delta$ from the current facilities pays, in expectation over its own coin, $p f + (1 - p)\delta$ with $p = \min\{\delta/f, 1\}$, which is at most $2\min\{\delta, f\}$; and once a facility is open within distance $\rho$ of $c$, every later demand $x$ of the cluster has $\delta \le d(x, c) + \rho$, so its expected cost, conditioned on the history, is at most $2(d(x, c) + \rho)$. This is a bound on the conditional expectation, not on the realized cost: such a demand may still open a facility and pay $f \gt d(x, c) + \rho$, with probability $\delta/f$. Summing these conditional expectations over the demands arriving after a stopping time (the first time a facility is open within $\rho$ of $c$) bounds the expected cost after it, by linearity of expectation. For a fixed order the demands of each cluster are split into $O(\log n)$ distance classes of geometrically increasing radius around $c$ (classes beyond a cutoff contribute only a constant factor), and each class contributes expected cost $O(f + \text{its optimal assignment cost})$; this gives (a). In random order, the first demand of a cluster to arrive is a uniformly random member of the cluster, so with constant probability it is within distance $O(a_c)$ of $c$; the key lemma is that the expected cost paid by the cluster until a facility opens within $O(a_c)$ of $c$ is $O(f + A_c)$, even though that first demand need not itself open a facility when another cluster's facility happens to be nearby (its cost is then bounded by its distance to that facility). Summing over clusters gives (b).

Key unstated prerequisites needed before this node is ready for formalization:

- The metric uncapacitated facility location problem with uniform opening costs, and the reduction of the infimum to finite near-optimal solutions.
- Randomized online algorithms against an oblivious adversary, and the random-order model in which the order is independent of the algorithm's coins.
- The per-cluster expected-cost lemma for fixed order, with the decomposition of each cluster into $O(\log n)$ geometric distance classes.
- The per-cluster expected-cost lemma for random order: expected cost $O(f + A_c)$ until a facility opens within distance $O(a_c)$ of the cluster center.

## Depends on

- [Metric Facility Location Instance](../../../TheoryOfComputation/np-completeness/set-systems-and-location/facility-location/metric-facility-location/metric-facility-location-instance.md)
- [Randomized online strategies against an oblivious adversary](randomized-online-strategies.md)

## Proof depends on

- [Metric Facility Location Instance](../../../TheoryOfComputation/np-completeness/set-systems-and-location/facility-location/metric-facility-location/metric-facility-location-instance.md)
- [Randomized online strategies against an oblivious adversary](randomized-online-strategies.md)

## Sources

- A. Meyerson, “Online facility location”, *Proceedings 42nd IEEE Symposium on Foundations of Computer Science* (2001), 426–431, [doi:10.1109/sfcs.2001.959917](https://doi.org/10.1109/sfcs.2001.959917) (main results as stated in the abstract: the $O(\log n)$ bound for adversarial order and the constant bound for random order).
