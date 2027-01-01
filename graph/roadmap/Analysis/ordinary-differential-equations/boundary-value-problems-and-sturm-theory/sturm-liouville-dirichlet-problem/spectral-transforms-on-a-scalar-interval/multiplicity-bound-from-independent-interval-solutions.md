# Multiplicity bound from independent interval solutions

On $I=(a,b)$ let $\tau f=r^{-1}(-(pf')'+qf)$, with real $p^{-1},q,r\in L^1_{\rm loc}(I)$ and $p,r>0$ almost everywhere. Let $A$ be a self-adjoint realization in $L^2(I,r\,dx)$ with separated endpoint conditions (a boundary condition at each limit-circle end, none at a limit-point end). Use an ordered spectral basis for $A$: at each step its vector is maximal in the remaining orthogonal reducing subspace, meaning that its spectral measure dominates all vector spectral measures there in the sense of absolute continuity. In particular, $\mu_\ell\ll\mu_j$ for $1\le j\le\ell$, so a $\mu_j$-null ambiguity does not affect a $\mu_\ell$-almost-everywhere assertion. For the resulting measures $\mu_j$ and spectral kernels $u_j$, the functions $u_1(\lambda,\cdot),\ldots,u_\ell(\lambda,\cdot)$ are linearly independent for $\mu_\ell$-almost every $\lambda$. Thus there are at most two nonzero ordered channels. If at least one endpoint is limit circle (all solutions at a fixed nonreal energy are square integrable near that end), the ordered multiplicity is one.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): independence is over the complex numbers for each energy outside the stated exceptional set.

## Proof depends on

- [Forward kernels for a scalar spectral transform](forward-kernels-for-a-scalar-spectral-transform.md): use the genuine endpoint solutions in the forward kernels, not arbitrary functions representing a multiplication model.

## Expansion

Attach the ordered-measure dominance and surjectivity argument excluding a measurable linear dependence on a set of positive $\mu_\ell$-measure (Lemma 9.13, p. 233), the two-dimensional solution space (Theorem 9.1), and the one linear restriction imposed at a limit-circle end by (9.20).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=244), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, last assertion of Lemma 9.13, p. 232 and proof on p. 233; §3.3, maximal vectors and ordered bases preceding Theorem 3.16, pp. 117–118; §9.1, Theorem 9.1, p. 218, and §9.2, Theorems 9.6 and 9.9, pp. 223, 227–228.
