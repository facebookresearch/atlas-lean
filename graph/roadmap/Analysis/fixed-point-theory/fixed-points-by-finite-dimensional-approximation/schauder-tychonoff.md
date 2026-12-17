# Schauder–Tychonoff fixed-point theorem

Let $C$ be a **nonempty compact convex** subset of a Hausdorff locally convex real topological vector space $E$. Every continuous $f:C\to C$ fixes some $x\in C$. Convexity uses real coefficients, so the theorem also applies to a complex locally convex space by restriction of scalars. There is no assumption that $E$ is normable, metrizable or complete.

Convexity means that $C$ contains the segment joining any two of its points. Compactness and continuity are for the subspace topology of $C$. Local convexity means that zero has a neighbourhood basis of convex sets, equivalently here that continuous seminorms generate the topology.

## Expansion

Statement prerequisites:

- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Compact space](../../../Topology/topological-spaces/neighbourhood-filters-and-limits/compact-space.md)
- [Continuous map](../../../Topology/topological-spaces/continuous-map.md)
- [Hausdorff space](../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)

Proof prerequisites:

- [Brouwer's theorem on a finite simplex](../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point-of-finite.md)
- [A compact subset of a Hausdorff space is closed](../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)

## Proof

Fix a neighbourhood $U$ of zero. The [weighted approximation](README.md) with $K=C$ supplies centres $a_1,\ldots,a_m\in C$ and a continuous weight map $w:C\to\Delta^{m-1}$. Write $b(t)=\sum_i t_i a_i$ for the barycentre map from the simplex to $C$. Then $b(w(y))-y\in U$ for every $y\in C$.

Brouwer's theorem says that every continuous self-map of the simplex of probability weights on a finite nonempty set has a fixed point. Apply it to the continuous **simplex self-map** $t\mapsto w(f(b(t)))$. If $t$ is its fixed point, $x=b(t)$ satisfies $x=b(w(f(x)))$, hence $x-f(x)\in U$. No affine independence of the centres is needed: it is the simplex of *weights*, not their convex hull, that is parametrised uniquely by its coordinates.

Now consider the displacement set $D=\{x-f(x):x\in C\}$. Every neighbourhood of zero meets $D$, so $0\in\overline D$. But $D$ is a continuous image of the compact set $C$, hence is compact and therefore closed in the Hausdorff space $E$. Thus $0\in D$, as required. This last step does not require a sequence of neighbourhoods or a convergent subsequence.

## Sources

- S. Cobzaș, [“Fixed point theorems in locally convex spaces—the Schauder mapping method”](https://doi.org/10.1155/FPTA/2006/57950), *Fixed Point Theory and Applications* (2006), Article 57950, §2, Lemma 2.1 and Theorem 2.3 (proof by finite approximation and compactness).
- F. Paulin, [*Topologie, analyse et calcul différentiel*, §4.6, Theorem 4.26, p.136](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=136), ENS 2008–09. Paulin states this as Tychonov's theorem and refers to Dugundji for a proof using Brouwer. Nonemptiness is necessary: the empty set has a continuous self-map but no point to fix.
- The [Tau Ceti transfer-operator roadmap, §3.1](https://github.com/TauCetiProject/TauCetiRoadmap/tree/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/ProbabilisticAndMetricNumberTheoryPartII) states the compact-convex fixed-point theorem in this generality.
