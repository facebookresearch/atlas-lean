# Monodromy theorem for generalized analytic functions

Let $U$ be a plane region in which each loop can be deformed within $U$ to the constant loop at its base point while keeping that point fixed. Let $\Phi$ be a generalized analytic function on $U$. Assume that for every $(f,D)\in\Phi$ and every curve in $U$ starting at a point of $D$, the element $(f,D)$ admits continuation along that curve. Then there exists a function $G:U\to\mathbb C$ that has a complex derivative at every point of $U$ and satisfies $G|_D=f$ for every $(f,D)\in\Phi$.

## Depends on

- [Is Plane Domain](../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Homotopy of plane curves with fixed endpoints](homotopy-of-plane-curves-with-fixed-endpoints.md)
- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Holomorphic function element](holomorphic-function-element.md)
- [Analytic continuation along a curve](analytic-continuation-along-a-curve.md)
- [Generalized analytic function on a plane region](generalized-analytic-function.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take the scalar field to be $\mathbb C$.

## Proof depends on

- [Analytic continuation by a chain of discs](continuation-by-a-chain-of-discs.md)
- [Analytic continuation along homotopic curves](continuation-along-homotopic-curves.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md): line segments joining points inside a disc.

## Expansion

Attach the polygonal-loop realization of a continuation chain through its common endpoint and the locality of holomorphy on a disc cover, used in Theorem 4.9.11 (p. 43).

- Prove that if $(f,D),(f^*,D^*)\in\Phi$ and $z\in D\cap D^*$, there is a closed polygonal path $\gamma$ in $U$ with initial and terminal point $z$ along which $(f,D)$ continues to $(f^*,D^*)$ (stated without proof in Ash and Novinger, 2004, §4.9, proof of Theorem 4.9.11, p. 43).
- Prove that then $f=f^*$ on $D\cap D^*$ ([Analytic continuation along homotopic curves](continuation-along-homotopic-curves.md)).
- Prove that the function $G$ defined on $U$ by $G=f$ on $D$ for $(f,D)\in\Phi$ has a complex derivative at every point of $U$ (Ash and Novinger, 2004, §4.9, proof of Theorem 4.9.11, p. 43).

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 4, §4.9, Monodromy Theorem 4.9.11, p. 43. [Original chapter on Robert Ash’s faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV4.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003075635id_/https://faculty.math.illinois.edu/~r-ash/CV/CV4.pdf).
