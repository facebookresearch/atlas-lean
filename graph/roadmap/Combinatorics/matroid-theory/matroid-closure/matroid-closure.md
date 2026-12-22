# Matroid closure

For a matroid $M$ with ground set $E$ and any subset $X$ of the ambient type, the closure of $X$ is the intersection of all flats of $M$ containing $X\cap E$. A basis of $Y\subseteq E$ is an inclusion-maximal independent subset of $Y$; a flat is maximal among ground-set subsets having a given basis. If $X\cap E$ is empty, its closure is the set of loops of $M$, which need not be empty.

Source: Mathlib, [`Matroid.closure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Matroid/Closure.lean#L135 "Matroid.closure").
