# Cofree T-algebras of rational coefficient algebras are rational

If A is a rational graded E*-algebra, the underlying coefficient algebra of the cofree T-algebra G_E(A) is rational. Here rational means a Q-vector space additively in every degree.

## Proof sketch

By the cofree adjunction, each parity group of $U_EG_E(A)$ is the group of coefficient-algebra maps from the corresponding one-generator free $T$-algebra to $A$, with addition induced by the coproduct. Filter by agreement on weights at most $r$. The kernel from stage $r$ to stage $r-1$ is the coefficient-module Hom from the weight-$r$ indecomposables into $A$: maps vanishing in all smaller positive weights kill the products of those weights. Conversely the polynomial or exterior presentation in the corresponding parity extends any such map by assigning the other homogeneous generators zero. Each kernel is uniquely divisible. An extension of uniquely divisible abelian groups is uniquely divisible, so induction starts at the trivial weight-zero quotient. Compatible restrictions give an algebra map on the full direct sum, and an inverse limit of uniquely divisible groups is uniquely divisible.

## Depends on

- [Both adjoints of the coefficient forgetful functor](../graded-operation-algebras/t-algebra-coefficient-forgetful-adjoints.md)
- [The weight laws of the power-approximation monad](../algebraic-approximation/power-approximation-weight-laws.md)

## Proof depends on

- [The exponential comparison for algebraic approximation](../algebraic-approximation/approximation-exponential-comparison.md)
- [The even free-power coefficient Hopf algebra is polynomial](../graded-operation-algebras/even-generator-free-power-polynomial-algebra.md)
- [The odd free-power coefficient Hopf algebra is exterior](../graded-operation-algebras/odd-generator-free-power-exterior-hopf-algebra.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Lemma 8.1 and proof, p. 363 (arXiv v2 Lemma 8.1).
