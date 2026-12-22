# Attaching all cells for one lifting step — definition

Given a family of arrows $a_i:A_i\to B_i$ and an arrow $p:X\to S$, index the cells by all commutative squares from $a_i$ to $p$. Assume the category has coproducts of the discrete shape given by this set of squares, and that the pushout of the two maps from the coproduct of domains (to $X$ and to the coproduct of codomains) exists. Then the next object is the pushout of the map from the coproduct of their domains to $X$ along the coproduct of the corresponding $a_i$.

Source: Mathlib, [`CategoryTheory.SmallObject.functorObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/SmallObject/Construction.lean#L104 "CategoryTheory.SmallObject.functorObj").
