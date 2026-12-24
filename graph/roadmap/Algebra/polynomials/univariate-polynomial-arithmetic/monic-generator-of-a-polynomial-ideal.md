# Monic generator of a nonzero polynomial ideal over a field

Let $F$ be a field and $I$ a nonzero ideal of $F[X]$, possibly the whole ring. There is a polynomial $f \in F[X]$ with leading coefficient $1$ such that $I=(f)$, the set of all polynomial multiples of $f$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 1, item 1.9, p. 11, existence of a monic generator.
- Mathlib, [`Polynomial.exists_monic_span`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MonicSpan.lean#L26-L32).
