# Parametrized adjunctions

Let $A,B,D$ be categories. Suppose $L$ assigns a functor $L_a:B\to D$ covariantly to each $a$ in $A$, and $R$ assigns a functor $R_a:D\to B$ contravariantly. A parametrized adjunction specifies an adjunction $L_a\dashv R_a$ for each $a$. For an arrow $u:a\to a′$, the transformations $L_a\Rightarrow L_{a′}$ and $R_{a′}\Rightarrow R_a$ must correspond under the mate bijection induced by the two adjunctions: precomposing with the first or postcomposing with the second must agree after transposing the arrows by adjunction.

## Idea

Varying the parameter changes the left adjoint covariantly and the right adjoint contravariantly. The mate condition says that these changes describe the same family of hom-set correspondences.

## Statements

- [Parametrized adjunctions](statement.md) — `CategoryTheory.ParametrizedAdjunction`.

## In Mathlib

- [If each left functor with its second argument fixed preserves the colimit of P.leftOp, the contravariant parameter functor at each fixed target preserves the limit of P — `CategoryTheory.ParametrizedAdjunction.preservesLimit_flip_obj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/ParametrizedLimits.lean#L34 "CategoryTheory.ParametrizedAdjunction.preservesLimit_flip_obj")
