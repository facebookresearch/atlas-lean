# Deformation retraction from a dense manifold sample

Let $M\subseteq\mathbb R^N$ be a nonempty compact smooth submanifold without boundary
of finite reach $\tau>0$ and condition number $1/\tau$. Take $0<\varepsilon<\sqrt{3/5}\,\tau$.
Let $X\subseteq M$ be finite and suppose every point of $M$ is at Euclidean distance
strictly less than $\varepsilon/2$ from some point of $X$.

Then $M$ is a deformation retract of $U=\bigcup_{x\in X} B_\varepsilon(x)$, with
open balls in $\mathbb R^N$. In fact, for the nearest-point projection $\pi:U\to M$,

$$
F(z,t)=t z+(1-t)\pi(z)\qquad (z\in U,\ 0\le t\le 1)
$$

is a homotopy in $U$ from $\pi$ viewed as a map into $U$ to the identity, fixing
$M$ throughout. In particular the singular homology groups $H_j(U)$ and $H_j(M)$
are isomorphic in every degree $j\ge 0$ with the same coefficients.

## Depends on

- [Manifold of smoothness class n](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth embeddings](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Nearest-point fibres in a union of sample balls](nearest-point-fibres.md)
- [Homotopy of continuous maps](../../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md)
- [Good pair $(X, A)$: a nonempty closed subspace $A$ of a topological space $X$ that is a deformation retract of some neighbourhood of $A$ in $X$](../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology/good-pair.md) for the convention on deformation retracts.
- [Singular homology functor](../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology-functor.md)

## Proof depends on

- [Nearest-point fibres in a union of sample balls](nearest-point-fibres.md) for the segment property.
- [Homotopy invariance of relative singular homology with coefficients in an abelian group $G$: maps of pairs $(X, A) \to (Y, B)$ homotopic through maps of pairs induce the same homomorphisms $H_n(X, A; G) \to H_n(Y, B; G)$](../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology/relative-homology-coefficients-homotopy-invariance.md) with empty subspaces.
- [Functoriality of the homomorphisms induced on relative singular homology with coefficients in an abelian group $G$: for maps of pairs $f\colon (X, A) \to (Y, B)$ and $g\colon (Y, B) \to (Z, C)$, $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id}_{(X,A)})_* = \mathrm{id}$](../../../../../Topology/algebraic-topology/homology-cohomology/singular-homology/relative-homology-induced-homomorphism-functorial.md) with empty subspaces.

## Sources

- P. Niyogi, S. Smale and S. Weinberger, [*Finding the Homology of Submanifolds with High Confidence from Random Samples*](https://math.uchicago.edu/~shmuel/NSW1.pdf),
  *Discrete & Computational Geometry*, online edition (2006), §§2–3 (OF3: on-manifold sample and tube),
  Proposition 3.1 (OF4) and §4 (OF7–OF10, especially the homotopy on OF8).
- Issue edition: [*Discrete & Computational Geometry* 39(1–3) (2008)](https://doi.org/10.1007/s00454-008-9053-2), Proposition 3.1 (not read; unverified).
