# Cubic-time SPR search for triplet supertrees

This page concerns the local search step of hill climbing for the triplet supertree problem. Given a current supertree, the step finds the tree with the highest triplet-similarity score among all trees reachable by one subtree prune and regraft (SPR) move. The page asks how fast that step can be done.

Let $P = (T_1, \dots, T_k)$ be a profile of $k$ rooted input trees, and let $n$ be the number of taxa appearing in them. Trees are rooted and fully binary. For a rooted tree $T$ let $\mathrm{Tr}(T)$ be the set of rooted triplets $ab|c$ it displays. For a supertree $T$ on all the taxa, the triplet-similarity score is $S(P, T) = \sum_{i=1}^k |\mathrm{Tr}(T_i) \cap \mathrm{Tr}(T)|$.

For a node $v$ of $T$ with subtree $T_v$ and a node $y$ outside $T_v$, $\mathrm{SPR}_T(v, y)$ is the tree obtained in two steps. First, prune $T_v$ by removing the edge above $v$ and suppressing the former parent of $v$. Second, regraft $T_v$ onto the edge above $y$. The full SPR neighbourhood of $T$ is the set of all trees $\mathrm{SPR}_T(v, y)$ over all such $v$ and $y$. The best tree in it is one maximizing $S(P, \cdot)$. Naive evaluation computes the score of every tree in the neighbourhood separately.

**Theorem.** After a one-time $O(kn^3)$ pass that counts how many of the $k$ input trees display each triplet over the $n$ taxa, the best tree in the full SPR neighbourhood of a supertree can be found in $O(n^3)$ time, compared with $O(kn^4)$ for naive evaluation.

## Depends on

- [Rooted triplet](../splits-compatibility-ultrametrics-and-upgma/triplet.md)
- [Cluster system displaying a triplet](../splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)
- [Triplet supertree problem](triplet-supertree-problem.md)

## Proof depends on

- [Triplet score change of one SPR move-down](triplet-score-change-of-one-spr-move-down.md)
- [SPR regraft above a node versus above its child](spr-regraft-above-a-node-versus-above-its-child.md)

## Expansion

Regrafting further away is a chain of one-step move-downs, so the score of every regraft position of a pruned subtree is a prefix sum along the tree, computed with $O(n^3)$ preprocessed triplet counts by dynamic programming.

## Sources

- H. T. Lin, J. G. Burleigh, O. Eulenstein, "Triplet supertree heuristics for the tree of life", BMC Bioinformatics 10 (Suppl 1): S8 (2009), section Solving the SPR-RS and SPR-S problems, subsection Time complexity, <https://doi.org/10.1186/1471-2105-10-s1-s8>, PMCID PMC2648750.
