# A unique MST recovers the true marker order

This page is about ordering markers on one linkage group of a mapping population. It asks when a minimum spanning tree of the complete marker graph, which any MST algorithm finds in polynomial time, gives the true chromosomal order of the markers, for pair weights that respect the enclosure of chromosomal segments.

**Setting.** Let $M = \{l_1,\dots,l_m\}$ be biallelic markers on one linkage group of a doubled-haploid (or backcross, haploid, RIL) mapping population, and let $P_{i,j} \in [0, \tfrac12]$ be the probability that an individual is recombinant between $l_i$ and $l_j$. A pair $(l_i,l_j)$ is **enclosed** in $(l_p,l_q)$ if the chromosomal segment spanned by $l_i,l_j$ lies inside the segment spanned by $l_p,l_q$. The basic genetic law is

$$(l_i,l_j) \text{ enclosed in } (l_p,l_q) \;\Longrightarrow\; P_{i,j} \le P_{p,q}.$$

A pair weight $w : M\times M \to \mathbb{R}$ is **semi-linear** if $w(i,j) \le w(p,q)$ whenever $(l_i,l_j)$ is enclosed in $(l_p,l_q)$. Examples: $w(i,j) = P_{i,j}$, $w(i,j) = \log P_{i,j}$, and $w(i,j) = -[P_{i,j}\log P_{i,j} + (1-P_{i,j})\log(1-P_{i,j})]$, which is increasing on $[0,\tfrac12]$. Let $G$ be the complete graph on $M$ with edge weights $w$. A **spanning tree** of $G$ is a tree whose vertices are all the markers; a **minimum spanning tree** (MST) is a spanning tree of least total edge weight. Write $l_{\pi(1)},\dots,l_{\pi(m)}$ for the markers in their true chromosomal order, where $\pi$ is the permutation that lists them in that order, and let $\Gamma$ be the path of $G$ that joins each $l_{\pi(k)}$ to $l_{\pi(k+1)}$.

**Lemma.** Let $w$ be semi-linear and let $\Gamma$ be the path of $G$ through the markers in their true chromosomal order; if, in addition, the minimum spanning tree of $G$ is unique, it is that path, so the true order is recovered by any MST algorithm (e.g. Prim's) in polynomial time.

## Depends on

- [Prim's algorithm returns a minimum spanning tree](../../../../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/prim-s-algorithm/prim-minimum-spanning-tree.md)
- [True marker order is a minimum TSP path](true-marker-order-is-a-minimum-tsp-path.md)

## Proof depends on

None.

## Expansion

In the true order $l_{\pi(1)},\dots,l_{\pi(m)}$, every non-adjacent pair encloses each adjacent pair lying between its endpoints, so its weight is at least theirs. Any spanning tree using a non-adjacent edge can therefore exchange it for an enclosed adjacent edge that reconnects the two components without increasing the weight; this exchange argument shows the path of adjacent pairs is a minimum spanning tree. When the MST is unique it must equal this path. With noisy or missing genotypes the MST is used as a starting point and refined by local TSP heuristics (2-opt and related moves).

## Sources

- Y. Wu, P. R. Bhat, T. J. Close, S. Lonardi, "Efficient and accurate construction of genetic linkage maps from the minimum spanning tree of a graph", PLoS Genetics 4(10) (2008) e1000212, Materials and Methods (ordering markers) and Lemma 2 of Supplementary Text S1, <https://doi.org/10.1371/journal.pgen.1000212>, PMCID PMC2556103.
