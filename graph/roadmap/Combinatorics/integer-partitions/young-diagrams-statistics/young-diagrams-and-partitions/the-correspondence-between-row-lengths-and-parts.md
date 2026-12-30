# The correspondence between row lengths and parts

A Young diagram consists of left-aligned rows of cells whose lengths decrease weakly from top to bottom. For every natural number $n$, the diagrams with $n$ cells are in bijection with partitions of $n$: take the multiset of row lengths in one direction and arrange the parts in nonincreasing order, allowing ties, in the other.

Source: Mathlib, [`YoungDiagram.equivPartition`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Partition/YoungDiagram.lean#L64 "YoungDiagram.equivPartition").
