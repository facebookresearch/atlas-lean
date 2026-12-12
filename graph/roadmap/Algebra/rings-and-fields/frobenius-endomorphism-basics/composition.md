# Adding iteration indices composes the Frobenius endomorphisms

In a commutative semiring $R$ with identity and exponential characteristic $q$, let $F_j:R\to R$ be the endomorphism $x\mapsto x^{q^j}$ for $j\geq0$. For all nonnegative $m,n$ the following is an equality of semiring endomorphisms:

$$ F_{m+n}=F_m\circ F_n. $$

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), §1.4, p. 10, for the description of positive iterates as repeated composition in prime-characteristic commutative rings. The equality including index zero for semirings is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [iterateFrobenius_add](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Frobenius.lean#L64 "iterateFrobenius_add").
