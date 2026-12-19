# Small classes of arrows

Fix a universe $w$ and a property $W$ of arrows in a category $C$. Form the type of triples $(X,Y,f)$ with $f:X\to Y$ satisfying $W$. The class $W$ is small in $w$ if this type is in bijection with a type in $w$; this counts arrows with their endpoints, not isomorphism classes of arrows.

## Idea

Each member includes its source and target. Bounding each individual hom-set would be a different size condition.

## Statements

- [Smallness measured in the arrow category](definition.md) (`CategoryTheory.MorphismProperty.IsSmall`)

## In Mathlib

- [Bounding the cardinality of the class](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/HasCardinalLT.lean#L30 "CategoryTheory.MorphismProperty.HasCardinalLT")
