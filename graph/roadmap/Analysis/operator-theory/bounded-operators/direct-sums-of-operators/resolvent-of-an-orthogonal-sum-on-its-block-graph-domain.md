# Resolvent of an orthogonal sum on its block graph domain

Let $A_j$ be self-adjoint operators, not necessarily bounded, on a countable family of separable complex Hilbert spaces $H_j$. On the Hilbert sum $H=\bigoplus_j H_j$ define $(Ax)_j=A_jx_j$ with domain

$$D(A)=\left\{x=(x_j)\in H:\ x_j\in D(A_j)\ \text{for all }j,\quad\sum_j\|A_jx_j\|^2<\infty\right\}.$$

The resulting $A$ is self-adjoint. Its spectrum and its bounded resolvent are given by

$$\sigma(A)=\overline{\bigcup_j\sigma(A_j)},\qquad (A-zI)^{-1}=\bigoplus_j(A_j-zI)^{-1}\quad(z\notin\sigma(A)).$$

The domain condition controls the images as well as the original coordinates. Here $z\notin\sigma(A)$ means that the shifted operator maps its domain bijectively onto $H$ with bounded inverse. Neither bounded block operators nor a common upper bound on their norms is required.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): the orthogonal sum consists of families with summable squared Hilbert norms and has squared norm equal to their sum.
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness includes equality of domains, not just symmetry on finitely supported vectors.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): each summand has a countable dense subset, as in the Hilbert-space convention of the source.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/separable-unbounded-spectral-multiplication.md): the multiplication model gives the inverse as multiplication by the reciprocal shifted symbol and yields the uniform bound outside the closure of the block spectra.
- [Adjoint of a bounded operator between Hilbert spaces](../hilbert-adjoint-operator.md): the coordinate injection and projection are adjoints; testing with single-coordinate vectors identifies the adjoint domain in the independent verification given in the description.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=101), AMS Graduate Studies in Mathematics 157 (2014), §2.5, definition (2.98) and Theorem 2.24, (2.99)–(2.100), p. 89. Teschl uses the nonreal-resolvent criterion (Theorem 2.19, pp. 86–87) and embeds a block Weyl sequence for the reverse inclusion. The supremum-norm formula for the bounded sum of block resolvents is posed as an exercise in Problem 2.27, p. 91; the reciprocal-distance formula for a self-adjoint resolvent is posed as an exercise in Problem 3.5, p. 111. The coordinate adjoint-domain check in the description is independent.
