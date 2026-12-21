# Algebraic independence persists up an algebraic coefficient tower

Let $R\to S\to A$ be a tower of commutative rings with identity, with $A$ an $R$-algebra by the composite. Suppose $S$ has no zero divisors and is algebraic over $R$: each $s\in S$ satisfies some nonzero polynomial over $R$. Let $(x_i)_{i\in I}$ be a family in $A$. If the evaluation homomorphism $R[X_i\mid i\in I]\to A$ at this family is injective, then the evaluation homomorphism $S[X_i\mid i\in I]\to A$ at the same family is injective. The no-zero-divisors hypothesis is on $S$, not on $A$.

## Sources

- J.-H. Evertse, [*Transcendence results*](https://pub.math.leidenuniv.nl/~evertsejh/dio12-4.pdf), Chapter 4, author’s PDF of 27 March 2012, Lemma 4.1(ii), p. 41, for a finite family in a field and the algebraic closure of the base inside that field. The pinned tower statement concerns commutative rings and arbitrary families.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AlgebraicIndependent.extendScalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/AlgebraicClosure.lean#L38 "AlgebraicIndependent.extendScalars").
