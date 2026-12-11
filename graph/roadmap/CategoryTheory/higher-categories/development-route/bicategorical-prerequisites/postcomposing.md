# Postcomposition between hom-categories

For objects a, b and c of a bicategory B, postcomposition is the functor B(b,c) → Fun(B(a,b),B(a,c)). A one-cell g is sent to f ↦ f ≫ g, with action on two-cells by right whiskering; a two-cell θ between the g is sent to the natural transformation with components f ◁ θ.

## References

- [CategoryTheory.Bicategory.postcomposing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Basic.lean#L486 "CategoryTheory.Bicategory.postcomposing"), Mathlib v4.36.0.
