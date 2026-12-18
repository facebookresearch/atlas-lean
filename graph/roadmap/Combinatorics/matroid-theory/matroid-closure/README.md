# Matroid closure

For a matroid $M$ with ground set $E$ and any subset $X$ of the ambient type, the closure of $X$ is the intersection of all flats of $M$ containing $X\cap E$. A flat is a subset of the ground set maximal among sets having a given basis; a basis of a subset is a maximal independent subset of it.

## Idea

For a matroid represented by vectors, the closure consists of the ground vectors lying in the linear span of the selected ones. A vector outside the ground set does not contribute to the span in this construction.

## Statements

- [Matroid closure](matroid-closure.md) (`Matroid.closure`)
