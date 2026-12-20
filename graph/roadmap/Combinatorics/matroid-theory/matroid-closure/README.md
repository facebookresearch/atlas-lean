# Matroid closure

For a matroid $M$ with ground set $E$ and any subset $X$ of the ambient type, the closure of $X$ is the intersection of all flats of $M$ containing $X\cap E$. A basis of $Y\subseteq E$ is an inclusion-maximal independent subset of $Y$; a flat is maximal among ground-set subsets having a given basis. If $X\cap E$ is empty, its closure is the set of loops of $M$, which need not be empty.

## Idea

For a matroid represented by vectors, the closure consists of the ground vectors lying in the linear span of the selected ones. A vector outside the ground set does not contribute to the span in this construction.

## Statements

- [Matroid closure](matroid-closure.md) (`Matroid.closure`)
