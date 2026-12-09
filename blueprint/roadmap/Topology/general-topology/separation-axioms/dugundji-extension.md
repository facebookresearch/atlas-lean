# Dugundji extension theorem for maps into locally convex spaces

Let $A$ be a nonempty closed subset of a metrizable space $X$, and let $f\colon A\to E$ be continuous. Suppose $E$ is a real topological vector space in which each point has a basis of convex neighbourhoods. Then $f$ has a continuous extension $g\colon X\to E$ such that

$$
g(X)\subseteq\operatorname{conv}(f(A)).
$$

Here convex combinations use ordinary real scalars. The hull is the **ordinary convex hull**: every new value is a finite convex combination of values already taken by $f$. No norm, completeness, countable neighbourhood basis or Hausdorff assumption on $E$ is needed.

## Expansion

Statement prerequisites:

- [Closed set](../../topological-spaces/open-and-closed-sets/closed-set.md)
- [Continuous map between topological spaces](../../topological-spaces/continuous-map.md)
- [Subspace topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)

Proof prerequisites:

- [Open ball in a pseudometric space](../../metric-spaces/metric-open-ball.md)
- [Normal space](normal-space.md)
- [The distance to a nonempty set vanishes exactly on its closure](../../metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md)
- [The distance to a set is 1-Lipschitz](../../metric-spaces/distance-to-a-set.md)

## Sources

- J. Dugundji, [*An extension of Tietze’s theorem*](https://msp.org/pjm/1951/1-3/pjm-v1-n3-p04-s.pdf#page=6), Pacific Journal of Mathematics **1** (1951), 353–367. Theorem 4.1 (pp. 357–358) states the result for a “locally convex linear space”; Corollary 4.2 allows nonclosed convex sets. The direct proof in §4.3 (pp. 358–359) tests continuity in convex neighbourhoods. This also gives the formulation above when local convexity does not include Hausdorffness.
- F. Paulin, [*Topologie, analyse et calcul différentiel*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=36), §1.8, remark following Th. 1.10, p. 36. The remark gives the weaker closed-convex-hull conclusion; Th. 1.10 itself is scalar-valued.
