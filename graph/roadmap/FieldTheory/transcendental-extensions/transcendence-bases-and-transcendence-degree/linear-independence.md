# An algebraically independent family is linearly independent

Let $A$ be a commutative algebra over a commutative ring $R$ with identity, and let $(x_i)_{i\in I}$ be algebraically independent over $R$. Then the $x_i$ are linearly independent in the underlying $R$-module of $A$: if a finitely supported family $(c_i)$ in $R$ satisfies $\sum_i c_i x_i=0$, then $c_i=0$ for every $i$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 9, p. 113, the paragraph before Example 9.1 comparing linear relations with homogeneous polynomials of degree one in the field setting. The pinned implication is over a commutative ring and allows arbitrary index sets.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AlgebraicIndependent.linearIndependent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/Basic.lean#L70 "AlgebraicIndependent.linearIndependent").
