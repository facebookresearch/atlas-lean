# Weighted UniFrac as earth mover's distance

This page asks how raw weighted UniFrac, a sum over the branches of a phylogeny, relates to optimal transport. The view is that two microbial communities are piles of mass at the leaves of the tree, and the cost of moving mass from one pile to the other is measured along the tree.

**Setting.** A rooted phylogeny on the taxa has branches $b = 1, \dots, B$ with lengths $l_b > 0$. For a community (sample) $i$ with taxon abundances at the leaves, let $p_{ib}$ be the proportion of individuals in sample $i$ that descend from branch $b$ (recursively: a leaf branch carries its leaf's abundance and an internal branch the sum over its child branches, normalized by the sample total). Raw weighted UniFrac between samples $i, j$ is
$$
d_w(i,j) = \sum_{b=1}^B l_b\, |p_{ib} - p_{jb}|.
$$
The abundance distribution $\mu_i$ of sample $i$ is the probability distribution on the leaves that gives each leaf the proportion of the individuals of sample $i$ found at that leaf. For leaves $u, v$, let $d_T(u,v)$ be the sum of the lengths $l_b$ of the branches on the path from $u$ to $v$ in the tree (the transport cost). A coupling of $\mu_i$ and $\mu_j$ is a probability distribution $\pi$ on pairs of leaves whose two marginals are $\mu_i$ and $\mu_j$. The earth mover's distance between $\mu_i$ and $\mu_j$ is
$$
\mathrm{EMD}(\mu_i, \mu_j) = \min_{\pi} \sum_{u,v} d_T(u,v)\, \pi(u,v),
$$
where the minimum is over all couplings $\pi$ of $\mu_i$ and $\mu_j$.

**Theorem.** For samples $i, j$, raw weighted UniFrac equals the earth mover's distance between the two abundance distributions on the tree, with branch lengths as transport costs:
$$
d_w(i,j) = \mathrm{EMD}(\mu_i, \mu_j).
$$

## Depends on

- [Coupling of two probability measures](../../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)
- [Raw and normalized weighted UniFrac distances](raw-and-normalized-weighted-unifrac-distances.md)

## Proof depends on

- [Coupling of two probability measures](../../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)

## Sources

- J. Fukuyama, "Emphasis on the deep or shallow parts of the tree provides a new characterization of phylogenetic distances", *Genome Biology* (2019), Background ('Weighted Unifrac', the paragraph after Eq. (3), where the result is credited to Evans and Matsen). <https://doi.org/10.1186/s13059-019-1735-y> (PMC6599322)
