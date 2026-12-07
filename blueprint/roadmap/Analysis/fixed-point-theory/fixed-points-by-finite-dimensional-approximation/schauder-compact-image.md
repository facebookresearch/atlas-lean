# Schauder's compact-image fixed-point theorem

Let $C$ be a nonempty closed convex subset of a real Banach space $E$, and let $f:C\to C$ be continuous. If the closure $K=\overline{f(C)}$ in $E$ is compact, then $f(x)=x$ for some $x\in C$. The same statement holds in a complex Banach space with real convexity.

It is the **whole image** that is required to be relatively compact. The image need not be closed, and the domain need be neither compact nor bounded. For example, $f(x)=1/(1+x)$ maps $[0,\infty)$ into itself with image $(0,1]$; its compact image closure is $[0,1]$.

Convex combinations use real coefficients. The closed convex hull of a set is the smallest closed convex set containing it. The ambient norm supplies the topology; completeness refers to the corresponding metric.

## Depends on

- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Continuous map](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Schauder–Tychonoff fixed-point theorem](schauder-tychonoff.md)
- [Compactness is equivalent to completeness and total boundedness](../../../Topology/uniform-spaces/compact-iff-complete-totally-bounded.md)

## Proof

In a Banach space the closed convex hull of a compact set is compact. Indeed, for every $\varepsilon>0$ take a finite $\varepsilon$-net $A\subseteq K$. Replacing each point of a convex combination by a nearby point of $A$ changes the combination by at most $\varepsilon$ in norm. The finite polytope $\operatorname{conv}(A)$ is compact (the continuous image of a simplex), so another finite $\varepsilon$-net covers it. This gives finite nets of radius $2\varepsilon$ for $\operatorname{conv}(K)$. Its closure is totally bounded and, being closed in a Banach space, complete, hence compact.

Set $H=\overline{\operatorname{conv}}(K)$. Since $C$ is closed and convex and contains $f(C)$, it contains $K$ and then $H$. The set $H$ is nonempty, compact and convex, and

$$ f(H)\subseteq f(C)\subseteq K\subseteq H\subseteq C. $$

Apply the Schauder–Tychonoff theorem to this invariant compact convex subset, not to all of $C$. The restriction $f|_H:H\to H$ is a continuous self-map, so it has a fixed point, which belongs to $C$. Completeness was used for compactness of $H$, not for the fixed-point step on $H$.

## Sources

- F. Paulin, [*Topologie, analyse et calcul différentiel*, §4.6, Theorem 4.27 and Exercise E.54, p.136](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=136), ENS 2008–09. The reduction by the closed convex hull is given there; its compactness is invoked as an exercise.
- S. Cobzaș, [“Fixed point theorems in locally convex spaces—the Schauder mapping method”](https://doi.org/10.1155/FPTA/2006/57950), *Fixed Point Theory and Applications* (2006), Article 57950, Theorem 2.3 and the discussion before Theorem 2.4 (compactness of the closed convex hull in a quasicomplete space).
- The [Tau Ceti transfer-operator roadmap, §3.1](https://github.com/TauCetiProject/TauCetiRoadmap/tree/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/ProbabilisticAndMetricNumberTheoryPartII) requests the compact-convex theorem used on the invariant hull here. For the Banach-space corollary itself, see Paulin, Theorem 4.27 and Exercise E.54 above.
