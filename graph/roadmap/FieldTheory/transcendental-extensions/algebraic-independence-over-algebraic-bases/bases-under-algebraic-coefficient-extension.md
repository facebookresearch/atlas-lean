# An algebraic coefficient extension preserves and reflects transcendence bases

Let $R\to S\to A$ be a compatible tower of commutative rings with identity. Suppose that $S$ has no zero divisors, every element of $S$ is algebraic over $R$, and $R$ acts faithfully on $S$. A family $(x_i)_{i\in I}$ in $A$ is a transcendence basis over $R$ if and only if it is a transcendence basis over $S$. For these rings the basis condition means that the family is algebraically independent and its range is a maximal algebraically independent subset of $A$. The equivalence tests the given family, not just its cardinality.

## Sources

- The Stacks Project, *Fields*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 9.26.5, Tag 030H](https://stacks.math.columbia.edu/tag/030H), proof, for the basis construction in a tower of fields, whose lower basis may be empty for an algebraic step.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 9, Definition 9.8 and Proposition 9.12, pp. 115–116, for the field interpretation of maximal independence. The pinned equivalence uses the maximal-independent-family definition for commutative algebras.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.IsAlgebraic.isTranscendenceBasis_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/AlgebraicClosure.lean#L99 "Algebra.IsAlgebraic.isTranscendenceBasis_iff").
