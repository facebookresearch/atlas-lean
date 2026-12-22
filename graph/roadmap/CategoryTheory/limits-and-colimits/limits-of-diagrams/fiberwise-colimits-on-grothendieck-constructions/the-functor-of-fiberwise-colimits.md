# The functor of fiberwise colimits

Let F be a functor from C to categories and let G map its Grothendieck construction to H. For every base arrow f from X to Y, assume the diagram obtained by transporting the fiber over X to the fiber over Y and then applying G has a colimit. There is a functor from C to H taking X to the colimit of G on the fiber over X; on f it takes the map induced by transport and the colimit injections.

Source: Mathlib, [`CategoryTheory.Limits.fiberwiseColimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Grothendieck.lean#L54 "CategoryTheory.Limits.fiberwiseColimit").
