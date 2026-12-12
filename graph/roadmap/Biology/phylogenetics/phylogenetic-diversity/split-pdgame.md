# Split-based phylogenetic diversity game

For a finite set $\mathcal{S}$ of unordered
pairs of subsets of $X$ and a weighting $\lambda$ of these pairs, the game $PD_\lambda$ whose
worth $PD_\lambda(M)$ at a coalition $M \subseteq X$ is the sum of $\lambda(A|B)$ over the pairs
$A|B \in \mathcal{S}$ with $A \cap M \neq \emptyset$ and $B \cap M \neq \emptyset$, the pairs in
$\mathcal{S}$ both of whose parts meet $M$.

## Sources

- introduced here, for the phylogenetic diversity of V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103, Section 5, Eq. (12), which is stated there for a split system $\mathcal{S}$ and the weightings of the splits of $X$ vanishing outside $\mathcal{S}$.
