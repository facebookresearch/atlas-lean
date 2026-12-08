# Schauder's compact-image fixed-point theorem

Let $C$ be a nonempty closed convex subset of a real Banach space $E$, and let $f:C\to C$ be continuous. If the closure $K=\overline{f(C)}$ in $E$ is compact, then $f(x)=x$ for some $x\in C$. The same statement holds in a complex Banach space with real convexity.

It is the **whole image** that is required to be relatively compact. The image need not be closed, and the domain need be neither compact nor bounded. For example, $f(x)=1/(1+x)$ maps $[0,\infty)$ into itself with image $(0,1]$; its compact image closure is $[0,1]$.

Convex combinations use real coefficients. The closed convex hull of a set is the smallest closed convex set containing it. The ambient norm supplies the topology; completeness refers to the corresponding metric.

## Expansion

Statement prerequisites:

- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Continuous map](../../../Topology/topological-spaces/continuous-map.md)

Proof prerequisites:

- [Schauder–Tychonoff fixed-point theorem](schauder-tychonoff.md)
- [Compactness is equivalent to completeness and total boundedness](../../../Topology/uniform-spaces/compact-iff-complete-totally-bounded.md)

## Sources

- F. Paulin, [*Topologie, analyse et calcul différentiel*, §4.6, Theorem 4.27 and Exercise E.54, p.136](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=136), ENS 2008–09. The reduction by the closed convex hull is given there; its compactness is invoked as an exercise.
- S. Cobzaș, [“Fixed point theorems in locally convex spaces—the Schauder mapping method”](https://doi.org/10.1155/FPTA/2006/57950), *Fixed Point Theory and Applications* (2006), Article 57950, Theorem 2.3 and the discussion before Theorem 2.4 (compactness of the closed convex hull in a quasicomplete space).
- The [Tau Ceti transfer-operator roadmap, §3.1](https://github.com/TauCetiProject/TauCetiRoadmap/tree/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/ProbabilisticAndMetricNumberTheoryPartII) requests the compact-convex theorem used on the invariant hull here. For the Banach-space corollary itself, see Paulin, Theorem 4.27 and Exercise E.54 above.
