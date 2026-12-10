# Irreducibility of the cyclotomic polynomials over the rationals

For every integer $n \ge 1$, the [$n$-th cyclotomic polynomial](cyclotomic-polynomial.md) $\Phi_n$, which has
[rational, indeed integer, coefficients](cyclotomic-polynomial-monic-integer-coefficients.md), is irreducible in
$\mathbb{Q}[X]$.

Mathlib defines the $n$-th cyclotomic polynomial over every ring as the image of an integer polynomial whose image in
$\mathbb{C}[X]$ is the product over the primitive $n$-th roots of unity in $\mathbb{C}$
([`Polynomial.int_cyclotomic_spec`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L244 "Polynomial.int_cyclotomic_spec")),
so its $n$-th cyclotomic polynomial over $\mathbb{Q}$ is the polynomial $\Phi_n$ of this page.

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>,
  Chapter 5, section "Cyclotomic extensions", p. 66, Theorem 5.10 and its two proofs (Dedekind's reduction modulo a
  prime $p$ not dividing $n$, and the Frobenius elements).
- Keith Conrad, *Cyclotomic extensions*, expository notes, PDF of 12 November 2025,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>, §5, p. 9 ("$\Phi_n(T)$ is irreducible over
  $\mathbb{Q}$"), proved there through Theorem 2.5, p. 4; Theorem 5.3, p. 10, gives the case of a prime power by
  Eisenstein's criterion.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842:
  [`Polynomial.cyclotomic.irreducible_rat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean#L190 "Polynomial.cyclotomic.irreducible_rat").
