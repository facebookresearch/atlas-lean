# Recursive van Emde Boas trees with excluded minimum

**Recursive van Emde Boas trees with excluded minimum**, over `RecursiveVanEmdeBoas`. At depth
`d` the universe has size `2^(2^d)` (`RecursiveVanEmdeBoas.universeSize_eq_pow`). Every subset has a
valid representation: depth zero uses cached extrema in `Fin 2`; a positive-depth tree is empty or
caches both extrema and keeps its minimum out of its depth-`d` clusters. The summary is a depth-`d`
tree representing exactly the nonempty cluster indices, via `VanEmdeBoas.Valid`. Coordinates are
`Fin.divNat` and `Fin.modNat`, with `x.val = x.divNat.val * universeSize d + x.modNat.val`.

On valid trees, membership and strict successor are total, insertion of an absent key and
deletion of a present key preserve the representation, and every such operational derivation
makes at most one immediate child invocation into a cluster or the summary. This counts even trivial
child invocations, so also bounds non-trivial calls. Empty-cluster singleton creation and
singleton-cluster clearing use no recursive invocation. The bound applies at every invocation,
not to the total number of calls across all depths; no running-time theorem is asserted.

## Sources

- E. D. Demaine, “Lecture 4: Divide and Conquer: van Emde Boas Trees”, MIT 6.046J, 2015; T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd edition, 2009, §20.3; P. van Emde Boas, R. Kaas and E. Zijlstra, “Design and Implementation of an Efficient Priority Queue”, *Mathematical Systems Theory* 10, 1977.
