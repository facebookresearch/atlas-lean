# A monochromatic line in a finite word space

For any finite alphabet $A$ and finite colour type $K$, there is a finite coordinate type $I$ in Lean’s lowest type universe such that every colouring $A^I\to K$ has a combinatorial line of one colour. A line fixes letters in some coordinates and fills the remaining, nonempty set of coordinates with a single common letter ranging over $A$; all resulting words have the same colour.

Source: Mathlib, [`Combinatorics.Line.exists_mono_in_high_dimension`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/HalesJewett.lean#L448 "Combinatorics.Line.exists_mono_in_high_dimension").
