# Normal morphisms of group objects

For group objects $H,G$ in a cartesian monoidal category, a map $i:H\to G$ is normal when it is monic, preserves the monoid operations, and conjugating $i(h)$ by $g$ factors through $i$: there is a map $G\times H\to H$ whose composite with $i$ is that conjugation map.

Source: Mathlib, [`CategoryTheory.IsMonHom.Normal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/Normal.lean#L59 "CategoryTheory.IsMonHom.Normal").
