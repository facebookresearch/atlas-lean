# Hales–Jewett theorem

For any finite alphabet $A$ and finite colour type $K$, there is a finite coordinate type $I$ in Lean’s lowest type universe such that for every colouring $C:A^I\to K$ there are a combinatorial line and a colour $c\in K$ with $C(w)=c$ for every word $w$ on the line. A line fixes letters outside a nonempty set of free coordinates and fills all free coordinates with the same letter from $A$. Neither $A$ nor $K$ is assumed nonempty. If $K$ is empty, take $I$ empty: there is one empty word and no colouring. If $A$ is empty but $K$ is not, take one free coordinate: the line has no words, and any $c\in K$ witnesses the colour condition.

## Idea

For two letters $a,b$ and $r\ge1$ colours, consider the $r+1$ words $a^i b^{r-i}$ of length $r$, for $0\le i\le r$. Two, at indices $i<j$, have the same colour. They form a line: fix the first $i$ letters to $a$ and the last $r-j$ to $b$, and let the intervening positions vary together.

## Statements

- [A monochromatic line in a finite word space](a-monochromatic-line-in-a-finite-word-space.md) (`Combinatorics.Line.exists_mono_in_high_dimension`)
