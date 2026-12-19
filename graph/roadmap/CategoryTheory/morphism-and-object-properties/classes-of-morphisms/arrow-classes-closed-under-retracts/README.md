# Arrow classes closed under retracts

A class $P$ of arrows in a category is stable under retracts if, whenever $g$ belongs to $P$ and $f$ is a retract of $g$ in the arrow category, $f$ also belongs to $P$. Such a retract consists of commutative squares from $f$ to $g$ and back whose composite is the identity square on $f$.

## Idea

Taking retracts independently at the two endpoints would miss a condition: the maps must also commute with the arrows being compared.

## Statements

- [Retracts in the arrow category](definition.md) (`CategoryTheory.MorphismProperty.IsStableUnderRetracts`)
