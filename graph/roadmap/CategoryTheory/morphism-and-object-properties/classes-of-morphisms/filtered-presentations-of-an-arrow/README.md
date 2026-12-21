# Filtered presentations of an arrow

Fix a class $P$ of arrows in a category $C$ and a size universe. An arrow $f:X\to Y$ belongs to its ind-class if there is a filtered category $J$ small in that universe, a diagram $D:J\to C$, a cone with vertex $X$ and legs $t_j$, and a colimit cocone with vertex $Y$ and legs $s_j$, such that every $t_j$ belongs to $P$ and $s_j\circ t_j=f$ for every $j$.

## Idea

The source stays fixed while the target is assembled from the diagram. Each factorisation passes through a stage using an arrow of the prescribed class.

## Statements

- [Presenting the target with a fixed source](definition.md) (`CategoryTheory.MorphismProperty.ind`)
