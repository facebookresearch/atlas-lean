# Cubic-time TBR search for triplet supertrees

This page concerns the local search step of hill climbing for the triplet supertree problem. Given a current supertree, the step finds the tree with the highest triplet-similarity score among all trees reachable by one tree bisection and reconnection (TBR) move. The page asks how fast that step can be done.

Let $P = (T_1, \dots, T_k)$ be a profile of $k$ rooted input trees, and let $n$ be the number of taxa appearing in them. Trees are rooted and fully binary. For a rooted tree $T$ let $\mathrm{Tr}(T)$ be the set of rooted triplets $ab|c$ it displays. For a supertree $T$ on all the taxa, the triplet-similarity score is $S(P, T) = \sum_{i=1}^k |\mathrm{Tr}(T_i) \cap \mathrm{Tr}(T)|$.

A TBR move on $T$ has three steps. First, it removes the edge above a node $v$, which splits off the subtree $T_v$. Second, it re-roots $T_v$ at one of its nodes $x$ by suppressing the old root of $T_v$ and subdividing the edge above $x$ with a new root. Third, it regrafts the re-rooted subtree onto the edge above a node $y$ of the remaining tree. A TBR move is therefore a subtree prune and regraft move followed by re-rooting the pruned subtree. The full TBR neighbourhood of $T$ is the set of all trees obtained this way. The best tree in it is one maximizing $S(P, \cdot)$. Naive evaluation computes the score of every tree in the neighbourhood separately.

**Theorem.** After a one-time $O(kn^3)$ pass that counts how many of the $k$ input trees display each triplet over the $n$ taxa, the best tree in the full TBR neighbourhood of a supertree can be found in $O(n^3)$ time, compared with $O(kn^5)$ for naive evaluation.

## Depends on

- [Rooted triplet](../splits-compatibility-ultrametrics-and-upgma/triplet.md)
- [Cluster system displaying a triplet](../splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)
- [Triplet supertree problem](triplet-supertree-problem.md)

## Proof depends on

- [Cubic-time SPR search for triplet supertrees](cubic-time-spr-search-for-triplet-supertrees.md)

## Expansion

A TBR move is an SPR followed by re-rooting the pruned subtree, and the best re-rooting of each subtree can be chosen independently of the regraft point, which keeps TBR at the same cubic bound.

## Sources

- H. T. Lin, J. G. Burleigh, O. Eulenstein, "Triplet supertree heuristics for the tree of life", BMC Bioinformatics 10 (Suppl 1): S8 (2009), section Solving the TBR-RS and TBR-S problems, subsection Time complexity, <https://doi.org/10.1186/1471-2105-10-s1-s8>, PMCID PMC2648750.
