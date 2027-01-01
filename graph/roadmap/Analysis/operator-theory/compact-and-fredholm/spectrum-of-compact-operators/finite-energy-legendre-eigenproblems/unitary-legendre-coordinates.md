# Unitary Legendre coordinates

In the complex Hilbert space $H=L^2((-1,1),dx;\mathbb C)$ with Lebesgue measure, let $P_n=P_n^0$ be the ordinary Legendre polynomial of degree $n$, for $n=0,1,\ldots$. Put $e_n=P_n/\|P_n\|_H$.

The $e_n$ form an orthonormal basis of $H$: they are pairwise orthogonal unit vectors with dense complex linear span. In coordinates, the map

$$
U:H\longrightarrow\ell^2(\mathbb N_0;\mathbb C),\qquad
(Uf)_n=\langle e_n,f\rangle_H=\int_{-1}^1\overline{e_n(x)}f(x)\,dx
$$

is unitary, that is, a linear isometry onto the space of square-summable complex sequences indexed from zero.

## Depends on

- [Associated Legendre functions on the interval](associated-legendre-functions-on-the-interval.md): order zero.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the complex integral giving each coefficient.
- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md): linear in the second argument.
- [Span of a set of vectors](../../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Dense subset of a topological space](../../../../../Topology/topological-spaces/open-and-closed-sets/dense-subset.md)

## Proof depends on

- [Legendre polynomial eigenmodes](finite-energy-legendre-polynomial-basis.md): nonzero, mutually orthogonal polynomials with dense span on the open interval.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific (2001), §6.1, Definition 6.1 and Example 6.4, pp. 125–126, §6.3, Lemma 6.25, Theorems 6.26 and 6.28 and Example 6.30, pp. 138–141, and §10.5, Example 10.32, p. 272, the orthogonal family after (10.39).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=275), AMS, Graduate Studies in Mathematics 157 (2014), §10.3, (10.31)–(10.32) and Theorem 10.7, (10.37), pp. 262–263 (not read; unverified); [§§1.1–1.2](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=55), (1.3)–(1.4), (1.13), Theorem 1.3 and the paragraph before Theorem 1.6, pp. 43–49 (not read; unverified).
- Pinned Mathlib: [construction from an orthonormal family with dense span](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L531-L550) and [the isometric equivalence and its coordinates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L374-L417).
