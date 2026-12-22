# Inducing a bicategory along an object map

Given a bicategory $C$ and a function $F:B\to C$ from a type, the induced bicategory has objects $B$. Its hom-category from $x$ to $y$ copies the 1-cells and 2-cells from $F(x)$ to $F(y)$. Identities, composites, whiskering, associators and unitors are inherited from $C$.

Source: Mathlib, [`CategoryTheory.Bicategory.InducedBicategory.bicategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/InducedBicategory.lean#L103 "CategoryTheory.Bicategory.InducedBicategory.bicategory").
