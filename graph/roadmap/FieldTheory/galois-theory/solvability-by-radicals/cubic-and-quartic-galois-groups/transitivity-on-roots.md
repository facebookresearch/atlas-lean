# The roots of an irreducible polynomial form one Galois orbit

Let $f\in F[X]$ be irreducible over a field $F$ and let $E/F$ be any extension in which $f$ splits. Identify the roots in the splitting field of $f$ with the roots in $E$ using an $F$-embedding of the splitting field into $E$. Under the resulting action of the Galois group of $f$, for any two roots in $E$ some group element takes the first to the second.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Proposition 4.5, p. 49, forward implication for separable polynomials in their splitting field. The declaration requires irreducibility but not separability and allows any extension in which the polynomial splits.
- Mathlib: [Polynomial.Gal.galAction_isPretransitive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PolynomialGaloisGroup.lean#L180 "Polynomial.Gal.galAction_isPretransitive").
