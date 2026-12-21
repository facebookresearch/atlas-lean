# The right Freyd category: definition

For a preadditive category $C$, its right Freyd category is the quotient of its arrow category by right homotopy. Objects are arrows $u:A\to B$. Morphisms to $v:D\to E$ are represented by commuting squares; two such squares are right homotopic if their components $B\to E$ differ by $v\circ h$ for some $h:B\to D$. The quotient uses this relation, with identities and composition inherited from the arrow category.

Source: Mathlib, [`CategoryTheory.Preadditive.RightFreyd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/FreydCategory/RightFreyd.lean#L43 "CategoryTheory.Preadditive.RightFreyd").
