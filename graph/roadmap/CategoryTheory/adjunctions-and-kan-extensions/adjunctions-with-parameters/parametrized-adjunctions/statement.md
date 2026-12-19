# Parametrized adjunctions

Let $A,B,D$ be categories. Suppose $L$ assigns a functor $L_a:B\to D$ covariantly to each $a$ in $A$, and $R$ assigns a functor $R_a:D\to B$ contravariantly. A parametrized adjunction specifies an adjunction $L_a\dashv R_a$ for each $a$. For an arrow $u:a\to a′$, the transformations $L_a\Rightarrow L_{a′}$ and $R_{a′}\Rightarrow R_a$ must correspond under the mate bijection induced by the two adjunctions: precomposing with the first or postcomposing with the second must agree after transposing the arrows by adjunction.

Source: Mathlib, [`CategoryTheory.ParametrizedAdjunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Parametrized.lean#L53 "CategoryTheory.ParametrizedAdjunction").
