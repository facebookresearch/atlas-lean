# Convergence of pairwise migration to the ideal free distribution

Let $H\ge 1$ be an integer and $M>0$ the total density. A population state is a vector
$p\in\Delta_H$ of nonnegative patch shares with $\sum_{i=1}^H p_i=1$.
Let $V_i:[0,\infty)\to\mathbb R$ be continuous and strictly decreasing, and let
$u_i(p)=V_i(Mp_i)$ be the payoff in patch $i$. Label the patches in nonincreasing
order of $r_i=V_i(0)$, in any order within ties.

For each destination $j$ let $\varphi_j:[0,\infty)\to[0,\infty)$ be continuous,
with $\varphi_j(0)=0$ and $\varphi_j(s)>0$ for every $s>0$.
An individual in patch $i$ moves to patch $j$ at rate

$$
T_{ij}(p)=\varphi_j\bigl(\max\{u_j(p)-u_i(p),0\}\bigr).
$$

An empty patch is eligible as a destination, but equal payoffs induce no movement
between the two patches. For every $p^0\in\Delta_H$, there exists a continuously
differentiable path $p:[0,\infty)\to\Delta_H$ satisfying $p(0)=p^0$ and

$$
\dot p_i(t)=\sum_{j=1}^H\bigl(p_j(t)T_{ji}(p(t))-p_i(t)T_{ij}(p(t))\bigr)
\qquad(1\le i\le H,\ t\ge 0),
$$

with the right derivative at zero. Every such path converges as $t\to\infty$ to the
unique ideal free distribution $p^*$, whether it occupies all patches or only some.

## Depends on

- [Standard simplex](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)
- [Ideal free distribution](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/ideal-free-distribution/is-ifd.md)
- [Existence and uniqueness of the ideal free distribution](existence-and-uniqueness-of-the-ideal-free-distribution.md)
- [Impartial pairwise comparison protocol](../../../../GameTheory/noncooperative-games/evolutionary-dynamics-and-revision-protocols/ipc-protocol.md)
- [Mean dynamic of a revision protocol](../../../../GameTheory/noncooperative-games/evolutionary-dynamics-and-revision-protocols/mean-dynamic.md)
- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md)
- [Derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md)
- [Peano existence theorem on a cylinder](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/euler-polygons-and-the-peano-theorem/peano-existence-theorem-on-a-cylinder.md)
- [The mean dynamic preserves the total mass](../../../../GameTheory/noncooperative-games/evolutionary-dynamics-and-revision-protocols/sum-mean-dynamic.md)
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Chain rule in one variable](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Compactness of the standard simplex](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/is-compact-simplex.md)
- [Closed subsets of compact spaces are compact](../../../../Topology/compactness/closed-subset-compact.md)
- [Attainment of a maximum](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Attainment of a minimum](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)

## Sources

- Global existence and convergence for the continuous destination rates specified above are derived here.
- Definitions: [pairwise comparison protocol](../../../../GameTheory/noncooperative-games/evolutionary-dynamics-and-revision-protocols/ipc-protocol.md), [mean dynamic](../../../../GameTheory/noncooperative-games/evolutionary-dynamics-and-revision-protocols/mean-dynamic.md) and [ideal free distribution](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/ideal-free-distribution/is-ifd.md).
