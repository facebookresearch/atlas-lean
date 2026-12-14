# The Galois group acts faithfully on the roots

Let $F$ be a field, $f\in F[X]$ a polynomial, $S$ its splitting field over $F$, and $E/F$ a field extension in which $f$ splits. Write $R$ for the set of distinct roots of $f$ in $E$, with $R=\varnothing$ by convention for the zero polynomial. Identify the roots in $S$ with $R$ by an $F$-embedding $S\hookrightarrow E$. The resulting permutation representation

$$
\operatorname{Aut}_F(S)\longrightarrow\operatorname{Sym}(R)
$$

is injective. Here an automorphism acts on a root by acting on its preimage in $S$ and then mapping the result back to $E$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 3, “The Galois group of a polynomial”, pp. 44–45, through the identification with a subgroup of the symmetric group; for a separable polynomial and its splitting field.
- Keith Conrad, [*Galois Groups as Permutation Groups*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisaspermgp.pdf), §2, p. 1, paragraph following Example 2.2; for the action on the roots of a nonzero polynomial in its splitting field.
- [Mathlib’s faithful permutation representation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PolynomialGaloisGroup.lean#L211 "Polynomial.Gal.galActionHom_injective"), [transport of roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PolynomialGaloisGroup.lean#L147 "Polynomial.Gal.rootsEquivRootsAux"), and [zero-polynomial root-set convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L610 "Polynomial.rootSet_zero"), for the formulation with any extension field in which the polynomial splits.
