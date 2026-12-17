# Testing algebraic independence on either side of an integral coefficient extension

Let $R\to S\to A$ be a tower of commutative rings with identity using the composite action of $R$ on $A$. Suppose $S$ has no zero divisors, is integral over $R$, and the scalar action of $R$ on $S$ is faithful. For every indexed family in $A$, evaluation of polynomials at the family is injective with coefficients in $R$ if and only if it is injective with coefficients in $S$. Integrality here requires a monic relation for each element of $S$; faithfulness means that two scalars acting identically on all of $S$ are equal.

## Sources

- J.-H. Evertse, [*Transcendence results*](https://pub.math.leidenuniv.nl/~evertsejh/dio12-4.pdf), Chapter 4, author’s PDF of 27 March 2012, Lemma 4.1(ii), p. 41, for comparison of fields of coefficients for finite families in the relative-closure case. The pinned equivalence gives the stated hypotheses for an integral ring extension.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.IsIntegral.algebraicIndependent_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/AlgebraicClosure.lean#L86 "Algebra.IsIntegral.algebraicIndependent_iff").
