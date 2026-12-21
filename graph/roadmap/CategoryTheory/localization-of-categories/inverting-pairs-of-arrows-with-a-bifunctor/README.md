# Inverting pairs of arrows with a bifunctor

Let $C_1,C_2,E$ be categories and let $W_i$ be a class of arrows in $C_i$. A bifunctor $F:C_1\times C_2\to E$ inverts the pair of classes when $F(f_1,f_2)$ is an isomorphism for every $f_1$ in $W_1$ and $f_2$ in $W_2$.

## Idea

The test concerns a pair of arrows at once. It does not presume that either chosen class contains all identity arrows.

## Statements

- [Inverting pairs of arrows with a bifunctor](statement.md) (`CategoryTheory.MorphismProperty.IsInvertedBy₂`).

## In Mathlib

- [Inversion in four variables (`IsInvertedBy₄`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Quadrifunctor.lean#L35 "CategoryTheory.MorphismProperty.IsInvertedBy₄")
- [Inversion in three variables (`IsInvertedBy₃`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Trifunctor.lean#L38 "CategoryTheory.MorphismProperty.IsInvertedBy₃")
