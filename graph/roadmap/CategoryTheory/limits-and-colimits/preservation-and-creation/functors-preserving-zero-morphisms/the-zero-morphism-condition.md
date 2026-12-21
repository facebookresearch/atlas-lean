# The zero morphism condition

Let $C,D$ be categories with zero morphisms: each pair $X,Y$ has a distinguished arrow $0_{X,Y}$ that stays zero under composition on either side. A functor $F:C\to D$ preserves zero morphisms if $F(0_{X,Y})=0_{F(X),F(Y)}$ for every pair of objects $X,Y$ of $C$.

Source: Mathlib, [`CategoryTheory.Functor.PreservesZeroMorphisms`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Zero.lean#L47 "CategoryTheory.Functor.PreservesZeroMorphisms").
