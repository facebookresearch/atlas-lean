# Neighbour-joining has sup-norm radius one half

This page is about the stability of the neighbour-joining algorithm. It asks how far, in the largest-entry sense, a distance matrix can be from the distances of a weighted tree while neighbour-joining still returns a tree with the topology of that tree.

**Setting.** Taxa $1, \dots, n$ have a matrix $D = (D_{ij})$ of pairwise distances. $\mathrm{NJ}(D)$ is the tree that the neighbour-joining algorithm decodes from $D$. The algorithm recursively agglomerates the two closest taxa, with their distances adjusted for their proximity to all other taxa, and it returns both a topology and branch lengths. $T$ is a weighted unrooted tree with leaves $1, \dots, n$, edge set $E(T)$ and edge lengths $\ell_e$ for $e \in E(T)$. Its tree metric $D_T$ gives, for taxa $i$ and $j$, the sum of the lengths $\ell_e$ on the path from $i$ to $j$ in $T$. A distance matrix is **additive** if it equals $D_T$ for some weighted tree $T$, and $D_T$ is then an additive tree metric. The $\ell_\infty$ norm is the maximum element-wise difference, $\|D - D_T\|_\infty = \max_{i,j} |D_{ij} - (D_T)_{ij}|$.

**Theorem.** (Stability of neighbour-joining) If $\|D - D_T\|_\infty < \tfrac12 \min_{e \in E(T)} \ell_e$ for an additive tree metric $D_T$, then $\mathrm{NJ}(D)$ has the topology of $T$.

## Depends on

- [Atteson's theorem: neighbor joining has sup-norm radius one half](../atteson-s-theorem-on-neighbor-joining/nj-run-splits-of-abs-sub-lt.md)

## Proof depends on

None.

## Expansion

This is the $\ell_\infty$ radius $1/2$ of neighbour-joining.

## Sources

- M. Macaulay, A. Darling, M. Fourment, "Fidelity of hyperbolic space for Bayesian phylogenetic inference", PLoS Computational Biology 19(4) (2023) e1011084, Theorem 2, <https://doi.org/10.1371/journal.pcbi.1011084>, PMCID PMC10166537.
