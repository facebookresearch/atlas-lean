# NeighborNet split-weight estimator

This page defines how the second stage of NeighborNet gives non-negative weights to the splits that are compatible with a fixed circular ordering of the taxa. The weights are chosen from the observed distances between the taxa.

**Setting.** Let $X$ be a set of $n$ taxa. A split $A|B$ is a bipartition of $X$ into non-empty parts; its split pseudometric is $\delta_{A|B}(i,j) = 1$ if $A|B$ separates $i$ and $j$ and $0$ otherwise. A split system $\mathcal S$ is **circular** if there is an ordering $\theta = (x_1, \dots, x_n)$ such that, for every split, the part not containing $x_1$ is a contiguous interval of $\theta$. For a fixed $\theta$ the compatible splits are the $\binom n2$ interval splits

$$S_{pq} = \{x_p, \dots, x_q\} \mid X \setminus \{x_p, \dots, x_q\}, \qquad 1 < p \le q \le n,$$

and non-negative weights $\lambda = (\lambda_S)_{S \in \mathcal S}$ on this split system $\mathcal S$ define the circular metric $\hat d = \sum_{S \in \mathcal S} \lambda_S\, \delta_S$, the network analogue of an additive tree metric. The observed distances form a vector $d = (d_{ij})_{i<j}$ indexed by the $\binom n2$ pairs of taxa $x_i, x_j$, and $\hat d_{ij} = \hat d(x_i, x_j)$.

**Definition.** Given observed distances $d$ and an ordering $\theta$, NeighborNet chooses
$$\hat\lambda = \arg\min_{\lambda \ge 0} \sum_{i<j} \big(d_{ij} - \hat d_{ij}\big)^2 = \arg\min_{\lambda \ge 0} \|A\lambda - d\|_2^2,$$
where $A$ is the $\binom n2 \times \binom n2$ 0/1 matrix with $A_{(ij), S} = \delta_S(i,j)$.

## Expansion

The first stage of NeighborNet builds $\theta$ agglomeratively. It links clusters into a growing cycle, not into a tree, with a neighbor-joining-style selection criterion.

## Sources

- D. Bryant, D. H. Huson, "NeighborNet: improved algorithms and implementation", Frontiers in Bioinformatics 3:1178600 (2023), Section 4.1.1, <https://doi.org/10.3389/fbinf.2023.1178600>, PMCID PMC10548196.
