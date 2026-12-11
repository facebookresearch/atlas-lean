# An invariance test for reducing a self-adjoint operator

Let $A$ be self-adjoint on a complex Hilbert space $H$, let $H_1$ be a closed subspace, and let $P$ be the orthogonal projection onto $H_1$. Suppose $PD(A)\subseteq D(A)$ and $APu\in H_1$ for every $u\in D(A)$. Then $H_1$ reduces $A$: one has $PAu=APu$ for every $u\in D(A)$. In particular it is not enough here merely to specify the image subspace; the projection must preserve the operator domain.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Orthogonal projection](../../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [A complete subspace has an orthogonal projection](../../../../hilbert-spaces/of-complete-space.md)
- [Vectors with the same inner product against every vector are equal](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/inner-product-nondegenerate.md): for $v=(I-P)u$ the vector $PAv$ pairs to zero against $D(A)$ by (2.103), hence against every vector by density.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the pairing with a fixed vector is continuous, as needed in the density step.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=102), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.5, paragraph after Lemma 2.25 and equation (2.103), p. 90.
