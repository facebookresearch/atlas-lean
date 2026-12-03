# Precomposition between hom-categories

For objects a, b and c of a bicategory B, precomposition is the functor B(a,b) → Fun(B(b,c),B(a,c)). A one-cell f is sent to g ↦ f ≫ g, with action on two-cells by left whiskering; a two-cell η between the f is sent to the natural transformation with components η ▷ g.

## References

- [CategoryTheory.Bicategory.precomposing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Basic.lean#L472 "CategoryTheory.Bicategory.precomposing"), Mathlib v4.36.0.
