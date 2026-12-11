# An injective coefficient map preserves multiplicity at each original point

Let $f:A\hookrightarrow B$ be an injective unital homomorphism of commutative rings and $p\in A[X]$. Write $p_f$ for its coefficientwise image. For every $a\in A$ the multiplicity of $a$ in $p$ equals the multiplicity of $f(a)$ in $p_f$. For a nonzero polynomial this is the maximum power of the corresponding linear factor that divides it. The zero polynomial is included, with multiplicity defined to be zero at every point. The equality concerns points from $A$; it makes no assertion that every root in $B$ comes from $A$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), p. 31, equation (4) and the following discussion, for preservation of the exponents of linear factors under an isomorphism between splitting fields. The pinned equality holds for injective homomorphisms of commutative rings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.eq_rootMultiplicity_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L939 "Polynomial.eq_rootMultiplicity_map").
