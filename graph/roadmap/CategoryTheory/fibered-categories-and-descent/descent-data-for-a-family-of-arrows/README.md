# Descent data for a family of arrows

Let $F$ assign a category to each object of a category $C$ and restriction functors contravariantly to its arrows, coherently up to isomorphism (a pseudofunctor). Fix an object $S$ and arrows $u_i:X_i\to S$ indexed by a type $I$. Descent data choose $M_i\in F(X_i)$ for each $i$. For each $q:Y\to S$ and factorizations $q=u_i a=u_j b$, they give a map $a^*M_i\to b^*M_j$ in $F(Y)$, where the stars denote restriction. These maps commute with further restriction, are identities for identical factorizations and compose to the direct comparison for three factorizations.

## Idea

This formulation tests every common refinement, so it need not choose pairwise fibre products. Reversing the two factorisations supplies the inverse comparison.

## Statements

- [Descent data for a family of arrows: definition](statement.md) (`CategoryTheory.Pseudofunctor.DescentData`)

## In Mathlib

- [Interpreting descent data as coalgebras (`coalgebraEquivalence`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Descent/DescentDataAsCoalgebra.lean#L143 "CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.coalgebraEquivalence")
- [Comparing two descriptions of descent data (`descentDataEquivalence`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Descent/DescentDataPrime.lean#L319 "CategoryTheory.Pseudofunctor.DescentData'.descentDataEquivalence")
