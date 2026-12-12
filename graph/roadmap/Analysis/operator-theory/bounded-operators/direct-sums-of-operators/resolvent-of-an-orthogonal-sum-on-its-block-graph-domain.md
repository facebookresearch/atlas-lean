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

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/separable-unbounded-spectral-multiplication.md): in a real multiplication representation of each block a shifted inverse acts by the reciprocal symbol. Outside the closure of the combined spectra these multipliers are uniformly bounded by the reciprocal distance, so their direct sum is bounded. If $y_j=(A_j-zI)^{-1}x_j$, then $A_jy_j=x_j+zy_j$ shows that $y$ belongs to the stated domain.
- [Adjoint of a bounded operator between Hilbert spaces](../hilbert-adjoint-operator.md): the coordinate injections and projections are bounded adjoints of each other. Testing the adjoint of the sum on one coordinate forces its representing vector to have coordinates $A_jy_j$; summability of that vector gives exactly the displayed domain. The same projections commute with each shift on the domain, so a bounded inverse of the whole shift would restrict to a bounded inverse on every coordinate.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=101), AMS Graduate Studies in Mathematics 157 (2014), §2.5, definition (2.98) and Theorem 2.24, (2.99)–(2.100), p. 89. His proof uses the uniform resolvent estimate away from the union and embeds a Weyl sequence from a block for the reverse inclusion. The coordinate adjoint-domain verification supplies an alternative to his nonreal-resolvent criterion.
