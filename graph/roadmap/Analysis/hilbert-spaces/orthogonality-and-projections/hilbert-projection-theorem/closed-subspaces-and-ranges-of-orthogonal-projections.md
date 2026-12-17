# Closed subspaces as ranges of orthogonal projections

Let $H$ be a Hilbert space and $P:H\to H$ an orthogonal projection: $P$ is linear, $P^2=P$, and $\langle Px,y\rangle=\langle x,Py\rangle$ for all $x,y\in H$. Its range is closed, and $H$ is the orthogonal direct sum of $\operatorname{ran}P$ and $\ker P$. In other words, these two subspaces are perpendicular and every vector of $H$ has a unique expression as a sum of one vector from each.

Conversely, each closed linear subspace $M$ of $H$ is the range of a unique orthogonal projection. Its kernel is $M^\perp$, the set of vectors orthogonal to every vector in $M$.

## Depends on

- [Hilbert space](../../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Orthogonal projection](../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Range of a linear map as a subspace of its target](../../../../Algebra/modules/range-linear-map.md)
- [Kernel of a homomorphism from a group](../../../../GroupTheory/group-basics/group-homomorphism-kernel.md): the kernel for the underlying additive groups
- [Closed submodule of a module equipped with a topology](../../../../Topology/topological-modules/closed-linear-subspace.md)
- [Orthogonal complement in a Hilbert space](orthogonal-complement.md)

## Proof depends on

- [A complete subspace has an orthogonal projection](../orthogonal-projections/of-complete-space.md): the decomposition used to construct the projection

## Expansion

Attach the algebraic range–kernel decomposition of an idempotent (Theorem 8.2, pp. 187–188) and the closedness of orthogonal complements (Hunter and Nachtergaele, §6.2, Theorem 6.12, p. 130; G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (AMS, 2014), [§1.3, opening paragraph before Theorem 1.7, p. 49](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=61)), both used in the proof of Theorem 8.5(a) (p. 189).

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), §8.1: [Definition 8.3, p. 188](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=2); [Theorem 8.5(a)–(b) and the paragraph immediately before it, p. 189](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=3).

## Related topics

- [Distance to a subspace as the norm of the projection residual](../../derivatives-of-the-norm/inf-dist-eq-norm-sub-star-projection.md)
