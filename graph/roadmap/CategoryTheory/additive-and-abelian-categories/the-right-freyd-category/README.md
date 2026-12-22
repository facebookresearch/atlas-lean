# The right Freyd category

For a preadditive category $C$, its right Freyd category is the quotient of its arrow category by right homotopy. Objects are arrows $u:A\to B$. Morphisms to $v:D\to E$ are represented by commuting squares; two such squares are right homotopic if their components $B\to E$ differ by $v\circ h$ for some $h:B\to D$. The quotient uses this relation, with identities and composition inherited from the arrow category.

## Idea

One only tests the difference of the components at the targets. Insisting on a second factorization of the source components would impose a different relation.

## Statements

- [The right Freyd category: definition](statement.md) — `CategoryTheory.Preadditive.RightFreyd`.
