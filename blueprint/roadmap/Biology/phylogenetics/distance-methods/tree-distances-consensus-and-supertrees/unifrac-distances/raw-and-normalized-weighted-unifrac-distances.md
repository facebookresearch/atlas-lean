# Raw and normalized weighted UniFrac distances

This page defines weighted UniFrac, in raw and normalized form. It is a phylogenetic dissimilarity between two microbial communities (samples) that uses a rooted tree with branch lengths and the relative abundances of each community below each branch, not only presence and absence.

**Setting.** A rooted phylogeny on the taxa has branches $b = 1, \dots, B$ with lengths $l_b > 0$. For a community (sample) $i$ with taxon abundances at the leaves, let $p_{ib}$ be the proportion of individuals in sample $i$ that descend from branch $b$ (recursively: a leaf branch carries its leaf's abundance and an internal branch the sum over its child branches, normalized by the sample total).

**Definition.** For samples $i, j$, *Raw weighted UniFrac* and its normalized version are
$$
d_w(i,j) = \sum_{b=1}^B l_b\, |p_{ib} - p_{jb}|, \qquad d_{wn}(i,j) = \frac{\sum_b l_b\, |p_{ib} - p_{jb}|}{\sum_b l_b\,(p_{ib} + p_{jb})}.
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $d_w$ is a sum over branches, the contribution of branch $b$ is $l_b\,|p_{ib} - p_{jb}|$, the difference in descendant mass weighted by branch length. This difference is largest near the root. So deep branches (many descendants) contribute much to $d_w$, and weighted UniFrac emphasizes deep parts of the phylogeny. In the source's antibiotic time course, branches with at most 9 descendants carry only about 25% of weighted UniFrac.

## Sources

- J. Fukuyama, "Emphasis on the deep or shallow parts of the tree provides a new characterization of phylogenetic distances", *Genome Biology* (2019), Background ('Weighted Unifrac', Eqs. (2)–(3)). <https://doi.org/10.1186/s13059-019-1735-y> (PMC6599322)
