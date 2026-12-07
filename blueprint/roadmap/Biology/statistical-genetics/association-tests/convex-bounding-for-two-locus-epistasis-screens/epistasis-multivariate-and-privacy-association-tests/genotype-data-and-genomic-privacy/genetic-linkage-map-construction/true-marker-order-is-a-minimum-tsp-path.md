# True marker order is a minimum TSP path

This page is about ordering markers on one linkage group of a mapping population. It asks how the true chromosomal order of the markers relates to the minimum-weight traveling-salesman paths of the complete marker graph, when the pair weights respect the enclosure of chromosomal segments.

**Setting.** Let $M = \{l_1,\dots,l_m\}$ be biallelic markers on one linkage group of a doubled-haploid (or backcross, haploid, RIL) mapping population, and let $P_{i,j} \in [0, \tfrac12]$ be the probability that an individual is recombinant between $l_i$ and $l_j$. A pair $(l_i,l_j)$ is **enclosed** in $(l_p,l_q)$ if the chromosomal segment spanned by $l_i,l_j$ lies inside the segment spanned by $l_p,l_q$. The basic genetic law is

$$(l_i,l_j) \text{ enclosed in } (l_p,l_q) \;\Longrightarrow\; P_{i,j} \le P_{p,q}.$$

A pair weight $w : M\times M \to \mathbb{R}$ is **semi-linear** if $w(i,j) \le w(p,q)$ whenever $(l_i,l_j)$ is enclosed in $(l_p,l_q)$. Examples: $w(i,j) = P_{i,j}$, $w(i,j) = \log P_{i,j}$, and $w(i,j) = -[P_{i,j}\log P_{i,j} + (1-P_{i,j})\log(1-P_{i,j})]$, which is increasing on $[0,\tfrac12]$. Let $G$ be the complete graph on $M$ with edge weights $w$. A **traveling-salesman path** of $G$ is a path that visits every marker once and only once; its weight is the sum of the weights of its edges. Write $l_{\pi(1)},\dots,l_{\pi(m)}$ for the markers in their true chromosomal order, where $\pi$ is the permutation that lists them in that order.

**Lemma.** If $w$ is semi-linear, then the true chromosomal order of the markers is a minimum-weight traveling-salesman path of $G$.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the true order $l_{\pi(1)},\dots,l_{\pi(m)}$, every non-adjacent pair encloses each adjacent pair lying between its endpoints, so its weight is at least theirs. Any spanning tree using a non-adjacent edge can therefore exchange it for an enclosed adjacent edge that reconnects the two components without increasing the weight; this exchange argument shows the path of adjacent pairs is a minimum spanning tree, and a fortiori a minimum Hamiltonian path (a Hamiltonian path is a spanning tree). Markers with no recombinants between them (co-segregating) are collapsed first so that all weights are positive.

## Sources

- Y. Wu, P. R. Bhat, T. J. Close, S. Lonardi, "Efficient and accurate construction of genetic linkage maps from the minimum spanning tree of a graph", PLoS Genetics 4(10) (2008) e1000212, Materials and Methods (ordering markers) and Lemma 1 of Supplementary Text S1, <https://doi.org/10.1371/journal.pgen.1000212>, PMCID PMC2556103.
