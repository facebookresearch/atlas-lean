# Attaching all cells for one lifting step

Given a family of arrows $a_i:A_i\to B_i$ and an arrow $p:X\to S$, index the cells by all commutative squares from $a_i$ to $p$. Assume the category has coproducts of the discrete shape given by this set of squares, and that the pushout of the two maps from the coproduct of domains (to $X$ and to the coproduct of codomains) exists. Then the next object is the pushout of the map from the coproduct of their domains to $X$ along the coproduct of the corresponding $a_i$.

## Idea

Distinct squares with the same generating arrow can need different fillers. Indexing by squares rather than by generators keeps one copy for each request.

## Statements

- [Attaching all cells for one lifting step — definition](statement.md) (`CategoryTheory.SmallObject.functorObj`)
