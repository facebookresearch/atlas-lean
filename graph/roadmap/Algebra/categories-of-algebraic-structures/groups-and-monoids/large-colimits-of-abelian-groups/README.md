# Large colimits of abelian groups

For a diagram of abelian groups with carriers in a universe $w$, indexed by a category with decidable equality of objects, the colimit exists in abelian groups with carriers in $w$ if and only if its formal quotient of sums of labelled elements by additivity and the diagram relations is small in $w$. The indexing objects and arrows may lie in other universes.

## Idea

The construction can start in a larger universe. It is the size of the quotient after imposing the relations, not the raw number of formal generators, that determines whether it fits.

## Statements

- [Large colimits of abelian groups — statement](statement.md) (`AddCommGrpCat.hasColimit_iff_small_quot`)

## In Mathlib

- [Verify the universal property of the generators-and-relations cocone](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Grp/Colimits.lean#L252 "AddCommGrpCat.Colimits.colimitCoconeIsColimit")
