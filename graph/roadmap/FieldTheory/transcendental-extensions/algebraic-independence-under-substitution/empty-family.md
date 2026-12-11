# When the empty family is algebraically independent

Let $A$ be a commutative algebra over a commutative ring $R$ with identity, with structure map $\eta:R\to A$. The family in $A$ indexed by the empty set is algebraically independent over $R$ if and only if $\eta$ is injective. With no variables, the polynomial ring used to test independence is $R$ and evaluation is $\eta$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §§(1.1) and (1.3), pp. 1–2, for the structure map and evaluation in a polynomial algebra on an arbitrary index set.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 9, “Algebraic independence”, p. 113, for the injective-evaluation convention over a field. The pinned equivalence allows a noninjective coefficient map.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [algebraicIndependent_empty_type_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/Basic.lean#L53 "algebraicIndependent_empty_type_iff").
