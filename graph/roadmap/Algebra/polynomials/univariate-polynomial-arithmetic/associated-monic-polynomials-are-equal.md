# Associated monic polynomials are equal

Let $R$ be a semiring with identity, not necessarily commutative. Suppose $p,q \in R[X]$ are monic and associated: both have leading coefficient $1$, and $p u=q$ for some two-sided unit $u \in R[X]$. Then $p=q$.

Here the leading coefficient of the zero polynomial is $0$, so the zero polynomial is monic only in the trivial semiring.

## Sources

- Mathlib, [`Polynomial.eq_of_monic_of_associated`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Monic.lean#L227-L229), with [`Associated`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Associated.lean#L30-L31) and [`Polynomial.Monic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L50-L60).
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 1, item 1.9, p. 11, uniqueness of the monic generator over a field.
