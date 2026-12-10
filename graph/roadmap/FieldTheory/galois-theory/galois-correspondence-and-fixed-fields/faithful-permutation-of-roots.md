# The Galois group acts faithfully on the roots

Let $f\in F[X]$ be separable over the field $F$, let $E$ be a splitting field of $f$ over $F$, and write $R$ for the set of its roots in $E$. The homomorphism

$$
\operatorname{Gal}(E/F)\longrightarrow\operatorname{Sym}(R),\qquad \sigma\longmapsto(r\mapsto\sigma(r)),
$$

is injective: two $F$-automorphisms of $E$ that agree on $R$ are equal.

## Remarks

Mathlib’s [faithful permutation representation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PolynomialGaloisGroup.lean#L211 "Polynomial.Gal.galActionHom_injective") acts on the set of distinct roots in any extension field over which the polynomial splits; the acting group is the automorphism group of its splitting field over the base. The declaration does not require separability.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 3, “The Galois group of a polynomial”, pp. 44–45, through the identification with a subgroup of the symmetric group.
- Keith Conrad, [*Galois Groups as Permutation Groups*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisaspermgp.pdf), PDF of 13 April 2025, §2, p. 1, paragraph following Example 2.2.
