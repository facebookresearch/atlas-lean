# Choosing a terminal object as an empty limit

In a category $C$ with a terminal object (one admitting exactly one arrow from every object), Mathlib chooses the vertex of the limit of the empty diagram as its terminal object. The empty indexing category here uses Lean’s lowest universe.

Source: Mathlib, [`CategoryTheory.Limits.terminal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Terminal.lean#L68 "CategoryTheory.Limits.terminal").
