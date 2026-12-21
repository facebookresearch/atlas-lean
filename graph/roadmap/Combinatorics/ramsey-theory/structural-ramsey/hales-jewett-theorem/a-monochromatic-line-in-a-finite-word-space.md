# A monochromatic line in a finite word space

For any finite alphabet $A$ and finite colour type $K$, there is a finite coordinate type $I$ in Lean’s lowest type universe such that for every colouring $C:A^I\to K$ there are a combinatorial line and a colour $c\in K$ with $C(w)=c$ for every word $w$ on the line. A line fixes letters outside a nonempty set of free coordinates and fills all free coordinates with the same letter from $A$. Neither $A$ nor $K$ is assumed nonempty. If $K$ is empty, take $I$ empty: there is one empty word and no colouring. If $A$ is empty but $K$ is not, take one free coordinate: the line has no words, and any $c\in K$ witnesses the colour condition.

Source: Mathlib, [`Combinatorics.Line.exists_mono_in_high_dimension`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/HalesJewett.lean#L448 "Combinatorics.Line.exists_mono_in_high_dimension").
