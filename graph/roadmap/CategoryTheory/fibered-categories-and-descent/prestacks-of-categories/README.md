# Prestacks of categories

Let $C$ carry a Grothendieck topology and let $F$ be a contravariant pseudofunctor from $C$ to categories. It is a prestack if for every $S$ in $C$ and every $M,N$ in $F(S)$, the presheaf on the slice over $S$ that assigns to $p:T\to S$ the maps from the restriction of $M$ to that of $N$ is a sheaf for the induced topology.

## Idea

The objects at source and target of a morphism are already fixed. It is their local arrows that must agree on overlaps and glue uniquely; producing objects from local objects is a different descent question.

## Statements

- [Prestacks of categories](statement.md) — `CategoryTheory.Pseudofunctor.IsPrestack`.
