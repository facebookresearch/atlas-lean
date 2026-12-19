# Recovering manifold homology from the open-ball nerve

For a finite nonempty $X\subseteq\mathbb R^N$ and $\varepsilon>0$, let $U$ be the
union of the open Euclidean balls $B_\varepsilon(x)$ about $x\in X$. Use the
open-ball version of the ambient Čech complex $K$ (the
[ambient Čech complex](../../../../../Topology/algebraic-topology/topological-data-analysis/persistence-stability-and-filtrations/ambient-cech-complex.md)
uses closed balls; that convention is not used here): its nonempty faces are the
subsets $\sigma\subseteq X$ for which

$$
\bigcap_{x\in\sigma} B_\varepsilon(x)\ne\varnothing
$$

in $\mathbb R^N$. The geometric realization $|K|$ is homotopy equivalent to $U$.
If $U$ deformation retracts onto a manifold $M$, then $|K|$ is homotopy equivalent
to $M$ and the simplicial homology of $K$ agrees with the singular homology of $M$.
In particular, with real coefficients and $j\ge 0$,

$$
H_j(M;\mathbb R)\cong \ker\partial_j/\operatorname{im}\partial_{j+1}.
$$

Here $\partial_0=0$ and for $j\ge1$ the real boundary matrix $\partial_j$ has
columns indexed by the $j$-simplices and rows by the $(j-1)$-simplices of $K$.
Fix a vertex ordering. The entry for deleting vertex $i$ in the column simplex
is $(-1)^i$ (numbered from zero); all other entries vanish.

## Depends on

- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Nerve of a family of sets](../../../../../Topology/algebraic-topology/topological-data-analysis/simplicial-complexes-from-point-clouds/nerve.md)
- [Simplicial boundary matrix](../../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/boundary-matrix.md) for the signs in positive degrees; here the entries are real and the complex is not augmented.
- [Manifold of smoothness class n](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Homotopy of continuous maps](../../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md)
- [Good pair $(X, A)$: a nonempty closed subspace $A$ of a topological space $X$ that is a deformation retract of some neighbourhood of $A$ in $X$](../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology/good-pair.md) for the convention on deformation retracts.
- [Singular homology functor](../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology-functor.md)

## Proof depends on

- [Hausdorff space](../../../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md) and paracompactness of metric spaces for the open-cover theorem.
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Contractible space](../../../../../Topology/algebraic-topology/homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)
- [Nerve theorem for good covers](../../../../../Topology/algebraic-topology/topological-data-analysis/persistence-stability-and-filtrations/nerve-theorem.md) for the open cover of the Euclidean open set $U$.
- [Homotopy invariance of relative singular homology with coefficients in an abelian group $G$: maps of pairs $(X, A) \to (Y, B)$ homotopic through maps of pairs induce the same homomorphisms $H_n(X, A; G) \to H_n(Y, B; G)$](../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology/relative-homology-coefficients-homotopy-invariance.md) with empty subspaces.
- [Functoriality of the homomorphisms induced on relative singular homology with coefficients in an abelian group $G$: for maps of pairs $f\colon (X, A) \to (Y, B)$ and $g\colon (Y, B) \to (Z, C)$, $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id}_{(X,A)})_* = \mathrm{id}$](../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology/relative-homology-induced-homomorphism-functorial.md) with empty subspaces.

## Expansion

- The proof uses the comparison theorem: for a finite simplicial complex, the homology of its oriented simplicial chain complex with real coefficients is isomorphic to the singular homology of its geometric realization with real coefficients. Niyogi, Smale and Weinberger, §3.1, use it when they compute the homology of $U$ from the boundary matrices of the nerve. No page states this comparison yet; add one from a settled source and link it under `## Proof depends on`, after which this page needs no further breakdown.

## Sources

- P. Niyogi, S. Smale and S. Weinberger, [*Finding the Homology of Submanifolds with High Confidence from Random Samples*](https://math.uchicago.edu/~shmuel/NSW1.pdf),
  *Discrete & Computational Geometry*, online edition (2006), §3.1 (OF5–OF6: common intersections, nerve and real boundary matrices),
  Proposition 3.1 and §4 (OF4, OF7–OF8: retraction and homology).
- Mathlib, [`Metric.instParacompactSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/EMetricSpace/Paracompact.lean#L43), for paracompactness of the metric space $U$.
- U. Bauer, M. Kerber, F. Roll and A. Rolle, [*A Unified View on the Functorial Nerve Theorem and its Variations*](https://arxiv.org/pdf/2203.03571v6), arXiv:2203.03571v6, Theorem 5.9(1a, 2a) and Remark 5.12 (pp. 32–33; good open covers), §5.3 (p. 45). [*Expositiones Mathematicae* 41(4) (2023), 125503](https://doi.org/10.1016/j.exmath.2023.04.005) (not read; unverified).
