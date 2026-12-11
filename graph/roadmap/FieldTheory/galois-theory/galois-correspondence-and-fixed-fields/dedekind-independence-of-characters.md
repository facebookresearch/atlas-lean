# Dedekind's independence of characters

Let $M$ be a set with a multiplication and a two-sided identity $1_M$, and let $A$ be a commutative integral domain. Consider all functions $\chi:M\to A$ satisfying $\chi(1_M)=1$ and $\chi(xy)=\chi(x)\chi(y)$ for every $x,y\in M$. This family of functions is linearly independent over $A$: given finitely many distinct such maps $\chi_i$, the only coefficients $a_i\in A$ for which $\sum_i a_i\chi_i(x)=0$ for every $x\in M$ are $a_i=0$ for all $i$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 5, Theorem 5.14, p. 67; for $M$ a group and $A$ a field, with characters taking values in $A^\times$.
- Keith Conrad, [*Linear Independence of Characters*](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf), PDF of 5 April 2026, Theorem 2.1, pp. 1–2 (with the abelian-group convention of §1); for characters of an abelian group with values in the multiplicative group of a field.
- [Mathlib’s independence theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/LinearIndependent/Basic.lean#L516 "linearIndependent_monoidHom"), for a multiplication with identity and a commutative integral domain.
