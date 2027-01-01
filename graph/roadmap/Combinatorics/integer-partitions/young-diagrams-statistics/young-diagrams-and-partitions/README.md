# Young diagrams and partitions

A Young diagram consists of left-aligned rows of cells whose lengths decrease weakly from top to bottom. For every natural number $n$, the diagrams with $n$ cells are in bijection with partitions of $n$: take the multiset of row lengths in one direction and arrange the parts in nonincreasing order, allowing ties, in the other.

## Idea

Row lengths $3,1,1$ encode five cells. Sorting discards no data about the partition, since its parts were unordered to start with.

## Statements

- [The correspondence between row lengths and parts](the-correspondence-between-row-lengths-and-parts.md) (`YoungDiagram.equivPartition`)
