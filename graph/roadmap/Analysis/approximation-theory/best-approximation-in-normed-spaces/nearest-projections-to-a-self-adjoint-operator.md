# The operator-norm distance from a self-adjoint operator to the orthogonal projections

Let $A$ be a bounded self-adjoint operator on a nonzero separable complex Hilbert space $H$, and write $E$ for its spectral measure. Among **all** orthogonal projections $Q$ on $H$, not just those commuting with $A$, the minimum distance in operator norm is

$$
 d=\min_{Q=Q^*=Q^2}\|A-Q\|=\max_{\lambda\in\sigma(A)}\min\{|\lambda|,|1-\lambda|\}.
$$

One minimizer is $P=E([1/2,\infty))$, with no gap or eigenvalue assumption at $1/2$. It need not be the only minimizer: when $A=I/2$, every orthogonal projection attains the minimum.

For a positive contraction $0\le A\le I$, the idempotence defect alone determines the distance exactly:

$$
 d=\frac{1-\sqrt{1-4\|A-A^2\|}}{2}.
$$

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the spectral measure $E$ of $A$ is the unique projection-valued measure with $A=\int\lambda\,dE(\lambda)$; it defines $P$.
- [Projection-valued measures on a Hilbert space](../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): $E(B)$ is an orthogonal projection for every Borel set $B$, so $P$ is one of the competitors $Q$.
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): self-adjoint means $A^*=A$, and $Q^*$ is the adjoint of $Q$.
- [Orthogonal projection](../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md): the competitors are the bounded operators $Q$ on $H$ with $Q=Q^*=Q^2$.
- [Positive operator on a real or complex inner product space](../../operator-theory/bounded-operators/positive-operator-hilbert.md): $0\le A\le I$ means that $A$ and $I-A$ are positive.

## Proof depends on

- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [A self-adjoint element of a unital C*-algebra has real spectrum](../../operator-algebras/banach-algebras-and-functional-calculus/spectra-of-elements-in-c-algebras/cstar-hermitian-real-spectrum.md)

## Expansion

A good expansion links:

- A page stating that $\lambda\in\sigma(A)$ exactly when $E((\lambda-\eta,\lambda+\eta))\ne0$ for every $\eta>0$, and that $E(\mathbb R\setminus\sigma(A))=0$ (Teschl, Theorem 3.7, (3.55), and Corollary 3.8, (3.56), printed p. 110).
- A page stating that a bounded operator on a nonzero complex Hilbert space has nonempty compact spectrum.
- A page stating that for an orthogonal projection $Q$, a unit vector $x$ and a real $\lambda$, $\|(\lambda I-Q)x\|\ge\min\{|\lambda|,|1-\lambda|\}$.
- A page stating that a bounded self-adjoint $A$ with $0\le A\le I$ has spectrum in $[0,1]$.
- A page stating that $\|g(A)\|=\max_{\sigma(A)}|g|$ for every continuous $g:\mathbb R\to\mathbb C$, with $g(A)$ given by spectral integration.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.3, (1.29), printed p. 50, for the idempotence and symmetry of an orthogonal projection. The main result is derived here.
