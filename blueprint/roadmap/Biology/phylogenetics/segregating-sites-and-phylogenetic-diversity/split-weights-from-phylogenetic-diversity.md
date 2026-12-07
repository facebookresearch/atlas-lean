# Split weights from phylogenetic diversity

This page concerns phylogenetic diversity defined from a split weight function on a finite set of taxa. It asks how the split weights can be recovered from the diversities of all subsets of taxa.

Let $X$ be a finite set of taxa. A split $U|V$ is a bipartition of $X$ (the trivial split $\emptyset|X$ is allowed), and a split weight function $w$ assigns a non-negative weight $w_{U|V}$ to each split; a phylogenetic $X$-tree with branch lengths gives the split weight function whose value on the split induced by deleting an edge is that edge's length, and $0$ on all other splits. For $A \subseteq X$ let

$$
\mathcal{S}_A = \{B \subseteq X : B \cap A \neq \emptyset,\ A \setminus B \neq \emptyset\}.
$$

For a phylogenetic $X$-tree with branch lengths (or any split weight function $w$ on bipartitions $U|V$ of $X$), the **phylogenetic diversity** $\delta_A$ of $A$ is the total length of the smallest subtree connecting $A$, and with $\tilde w_B = w_{B|X\setminus B}/2$

$$
\delta_A = \sum_{B \in \mathcal{S}_A} \tilde w_B ;
$$

for a general split weight function this sum defines $\delta_A$.

**Theorem.** The split weights are recovered by Möbius-type inversion: for all nonempty $B \subsetneq X$, with the sum over all $A \subseteq X$ containing $B$,

$$
\tilde w_B = \frac{1}{2}\sum_{A \supseteq B} (-1)^{|A|-|B|+1} \delta_A .
$$

Theorem 4 prints this inversion "for all $B\subseteq X$", but, as for the corresponding inversion of segregation probabilities, its proof covers only nonempty proper subsets; the page restricts it accordingly.

## Expansion

The formula $\delta_A = \sum_{B \in \mathcal{S}_A} \tilde w_B$ has the same shape as the corresponding formula for segregating-site probabilities, so the inversion for segregation transfers to diversity by relabelling.

## Sources

- David Bryant, Steffen Klaere, The link between segregation and phylogenetic diversity, arXiv:1008.4625 (2010). <https://doi.org/10.48550/arXiv.1008.4625>. Published version: Journal of Mathematical Biology 64(1-2) (2012), 149–162, <https://doi.org/10.1007/s00285-011-0409-5>; the arXiv version states this result as Theorem 4 (Section 3).
