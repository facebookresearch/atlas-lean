# Bregman projection onto a closed convex set

Let $F : \bar D \to \mathbb R$ be a [Legendre function](legendre-function.md) on the closure of a nonempty open convex set
$D \subseteq \mathbb R^d$, with Bregman divergence $D_F$, and let $K \subseteq \bar D$ be closed and
[convex](../../../../Geometry/convex-geometry/convex-set.md), with $K \cap D \neq \emptyset$. For every $x \in D$, the function $y \mapsto D_F(y, x)$ has a unique
minimizer $z$ over $K$, the Bregman projection of $x$ onto $K$. The point $z$ lies in $K \cap D$, and

$$
D_F(y, x) \ge D_F(y, z) + D_F(z, x) \qquad \text{for every } y \in K .
$$

## Depends on

- [Legendre function](legendre-function.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [Legendre function](legendre-function.md)
- [First-order supporting inequality for a convex function](../../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)
- [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md)
- [Attainment of the minimum of a continuous function on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [Neighbourhood criterion for membership in the closure](../../../../Topology/topological-spaces/closure-neighbourhood-characterization.md)
- [Three-point identity for Bregman divergences](bregman-three-point.md)
- [Optimality criterion for convex problems](../../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-iff-forall-fderiv-nonneg.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 5.2, Lemma 5.2, pp. 70–71, which refers for a proof to N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games* (2006), Lemma 11.3 (not read; unverified). The source's inequality is quantified over the points $z$ of $K \cap D$, reusing the name of the projection; the statement takes the reading that the projection lies in $K \cap D$ and the inequality holds for every $y \in K$.
