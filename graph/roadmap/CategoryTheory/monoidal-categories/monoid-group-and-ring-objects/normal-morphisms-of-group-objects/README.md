# Normal morphisms of group objects

For group objects $H,G$ in a cartesian monoidal category, a map $i:H\to G$ is normal when it is monic, preserves the monoid operations, and conjugating $i(h)$ by $g$ factors through $i$: there is a map $G\times H\to H$ whose composite with $i$ is that conjugation map.

## Idea

This expresses invariance of the subgroup without talking about elements: one factorization handles every generalized pair $(g,h)$ at once.

## Statements

- [Normal morphisms of group objects](statement.md) (`CategoryTheory.IsMonHom.Normal`)
