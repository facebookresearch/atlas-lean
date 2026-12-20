# Sifted categories

A category $C$ is sifted if it is nonempty and its diagonal functor $C\to C\times C$ is final. The diagonal repeats each object and arrow in both coordinates. Finality here means that for any $x,y$ the category of pairs $x\to z\leftarrow y$ is nonempty and connected by zigzags; a map of pairs must commute with both legs.

## Idea

For a pair of objects, the diagonal condition concerns all their common targets together with the two chosen arrows. Any two choices must be related by a zigzag of maps of such pairs.

## Statements

- [The sifted category condition](the-sifted-category-condition.md) — `CategoryTheory.IsSifted`.
