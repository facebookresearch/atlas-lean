# Prepartitions of a rectangular box

A prepartition of a coordinate box $I$ consists of a finite set of boxes $J$, all contained in $I$, whose underlying half-open point sets are pairwise disjoint. It is not required that the subboxes cover $I$. The index set of coordinates need not be finite. In each coordinate the box contains points strictly above its lower endpoint and at or below its upper endpoint.

## Idea

Leaving gaps distinguishes a prepartition from a partition. Tags, when needed for a sum, are extra choices attached to these underlying boxes.

## Statements

- [Finite pairwise disjoint subboxes](finite-pairwise-disjoint-subboxes.md) (`BoxIntegral.Prepartition`)

## In Mathlib

- [The lower and upper coordinate bounds defining a box](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/BoxIntegral/Box/Basic.lean#L77 "BoxIntegral.Box") (`Analysis/BoxIntegral/Box/Basic`)
- [The lower part of a box cut by a coordinate hyperplane](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/BoxIntegral/Partition/Split.lean#L59 "BoxIntegral.Box.splitLower") (`Analysis/BoxIntegral/Partition/Split`)
- [The prepartition obtained by splitting at the centre](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/BoxIntegral/Partition/SubboxInduction.lean#L47 "BoxIntegral.Prepartition.splitCenter") (`Analysis/BoxIntegral/Partition/SubboxInduction`)
- [A prepartition equipped with tags](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/BoxIntegral/Partition/Tagged.lean#L41 "BoxIntegral.TaggedPrepartition") (`Analysis/BoxIntegral/Partition/Tagged`)
