# Transport of Ext classes by exact functors

An additive functor $F:C\to D$ between abelian categories with Ext, preserving finite limits and finite colimits, sends each $e\in\operatorname{Ext}^n_C(X,Y)$ to a class in $\operatorname{Ext}^n_D(FX,FY)$, for every natural number $n$. The universes in which the source and target Ext groups are small need not coincide.

## Idea

Apply the functor degreewise to complexes. Exactness preserves the quasi-isomorphisms inverted in forming the derived morphism represented by the class.

## Statements

- [Transport of Ext classes by exact functors](statement.md) (`CategoryTheory.Abelian.Ext.mapExactFunctor`)

## In Mathlib

- For the additive functor preserving finite limits and colimits above, its maps on Ext are bijective if it is fully faithful, preserves projectives and the source has enough projectives: [`CategoryTheory.Functor.mapExt_bijective_of_preservesProjectiveObjects`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/Ext/MapBijective.lean#L42 "CategoryTheory.Functor.mapExt_bijective_of_preservesProjectiveObjects").
