# Descent data for a family of arrows

For a contravariant pseudofunctor from a category to categories and a family $X_i\to S$, descent data select an object over each $X_i$. For every $Y\to S$ factoring through $X_i$ and $X_j$, they give a comparison from the first pulled-back object to the second over $Y$. Comparisons must agree with further pullback, be the identity when the two factorisations coincide, and compose to the direct comparison for any triple of factorisations.

## Idea

This formulation tests every common refinement, so it need not choose pairwise fibre products. Reversing the two factorisations supplies the inverse comparison.

## Statements

- [Descent data for a family of arrows: definition](statement.md) (`CategoryTheory.Pseudofunctor.DescentData`)

## In Mathlib

- [Interpreting descent data as coalgebras (`coalgebraEquivalence`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Descent/DescentDataAsCoalgebra.lean#L143 "CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.coalgebraEquivalence")
- [Comparing two descriptions of descent data (`descentDataEquivalence`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Descent/DescentDataPrime.lean#L319 "CategoryTheory.Pseudofunctor.DescentData'.descentDataEquivalence")
