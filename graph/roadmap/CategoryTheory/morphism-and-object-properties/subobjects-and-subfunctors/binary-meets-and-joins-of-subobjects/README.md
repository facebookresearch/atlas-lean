# Binary meets and joins of subobjects

For an object $B$ of a category with pullbacks, binary meets make its subobjects a meet-semilattice: take the pullback of the two representing monomorphisms. Separately, in a category with images and binary coproducts, binary joins make the subobjects of $B$ a join-semilattice: take the image of the induced map from the coproduct to $B$.

## Idea

For subsets, these constructions give intersection and union. Taking an image for the join removes duplicates when the two representatives overlap.

## Statements

- [Binary meets of subobjects](statement.md) (`CategoryTheory.Subobject.semilatticeInf`)
- [Binary joins of subobjects](binary-joins.md) (`CategoryTheory.Subobject.semilatticeSup`) — joins use images and binary coproducts rather than the pullbacks used for meets.
