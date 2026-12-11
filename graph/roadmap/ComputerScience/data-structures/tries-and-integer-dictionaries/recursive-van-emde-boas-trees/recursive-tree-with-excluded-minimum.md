# Recursive van Emde Boas trees with excluded minimum

**Recursive van Emde Boas trees with excluded minimum**, over `RecursiveVanEmdeBoas`. At depth
`d` the universe has size $2^{2^d}$ (`RecursiveVanEmdeBoas.universeSize_eq_pow`). Every subset has a
valid representation: depth zero uses cached extrema in $\mathrm{Fin}\,2$; a tree at depth $d+1$ is
empty or caches both extrema and keeps its minimum out of its depth-`d` clusters. The summary is a
depth-`d` tree representing exactly the nonempty cluster indices, via `VanEmdeBoas.Valid`.
Coordinates are `Fin.divNat` and `Fin.modNat`: for each key $x$ at depth $d+1$,
$x.\mathrm{val}$ equals $x.\mathrm{divNat}.\mathrm{val}\cdot\mathrm{universeSize}\,d+x.\mathrm{modNat}.\mathrm{val}$.

On a valid tree representing a set `S`, membership and strict successor admit a run for every query
`x`; insertion admits a run when $x\notin S$, and deletion when $x\in S$. Every such run returns the
correct answer: membership is true exactly when $x\in S$; strict successor returns the least element
of `S` strictly greater than `x`, or `none` if there is none. Insertion and deletion return valid
trees representing $S\cup\{x\}$ and $S\setminus\{x\}$, respectively. Each run records at most one
immediate child invocation, into a cluster or the summary, including trivial invocations but not
descendants. Creating a singleton in an empty cluster and clearing a singleton cluster are local
updates. This is not a running-time bound.

## Sources

- E. D. Demaine, “Lecture 4: Divide and Conquer: van Emde Boas Trees”, MIT 6.046J, 2015; T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd edition, 2009, §20.3; P. van Emde Boas, R. Kaas and E. Zijlstra, “Design and Implementation of an Efficient Priority Queue”, *Mathematical Systems Theory* 10, 1977. Demaine's Lecture 4, INSERT lines 8–10 and DELETE lines 7–9, permits two calls, one of constant cost. It does not give the one-call bound counting trivial calls for that pseudocode; that bound is specific to the local-update rules of `Runs`.
