# Generalized UniFrac distance

This page defines generalized UniFrac, a family of phylogenetic dissimilarities between two microbial communities (samples) on a rooted tree with branch lengths. A tuning parameter sets how much weight branches with more or less abundant descendants receive.

**Setting.** A rooted phylogeny on the taxa has branches $b = 1, \dots, B$ with lengths $l_b > 0$. For a community (sample) $i$ with taxon abundances at the leaves, let $p_{ib}$ be the proportion of individuals in sample $i$ that descend from branch $b$ (recursively: a leaf branch carries its leaf's abundance and an internal branch the sum over its child branches, normalized by the sample total). For samples $i, j$, the normalized weighted UniFrac is
$$
d_{wn}(i,j) = \frac{\sum_b l_b\, |p_{ib} - p_{jb}|}{\sum_b l_b\,(p_{ib} + p_{jb})}.
$$

**Definition.** For samples $i, j$, *Generalized UniFrac* with $\alpha \in [0,1]$:
$$
d_g(i,j,\alpha) = \frac{\sum_b l_b\,(p_{ib} + p_{jb})^\alpha \left|\dfrac{p_{ib} - p_{jb}}{p_{ib} + p_{jb}}\right|}{\sum_b l_b\,(p_{ib} + p_{jb})^\alpha},
$$
with terms having $p_{ib} + p_{jb} = 0$ omitted; $\alpha = 1$ gives $d_{wn}$.

## Depends on

- [Raw and normalized weighted UniFrac distances](raw-and-normalized-weighted-unifrac-distances.md)

## Proof depends on

None.

## Expansion

Since $d_g$ is a sum over branches, each branch has its own share in it. Unweighted UniFrac emphasizes shallow parts of the phylogeny and weighted UniFrac deep parts, with generalized UniFrac in between as $\alpha$ varies.

## Sources

- J. Fukuyama, "Emphasis on the deep or shallow parts of the tree provides a new characterization of phylogenetic distances", *Genome Biology* (2019), Background ('Generalized Unifrac', Eq. (4) and the paragraph after it). <https://doi.org/10.1186/s13059-019-1735-y> (PMC6599322)
