# The coupling matrix of edge weights is symmetric

Let $V$ be a set of oscillators and $E$ a finite set of edges, where each edge $e$ runs from an oscillator $\mathrm{tail}(e)$ to an oscillator $\mathrm{head}(e)$; loops and parallel edges are allowed. Let each edge $e$ have a real weight $\delta_e$. The [coupling matrix](../../coupled-oscillators/edge-coupling-matrix.md) $A$ of these weights has as its entry $A_{ij}$ the sum of $\delta_e$ over the edges $e$ joining $i$ and $j$, in either direction. It is symmetric:

$$A_{ij} = A_{ji} \qquad \text{for all } i, j \in V.$$

## Sources

- T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022), 4721, Eq. (1), <https://doi.org/10.1038/s41467-022-31733-2>, PMCID PMC9372149, for the weighted adjacency matrix $A$ of an undirected graph.
