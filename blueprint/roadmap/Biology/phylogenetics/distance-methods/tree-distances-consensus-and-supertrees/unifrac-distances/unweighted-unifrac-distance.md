# Unweighted UniFrac distance

This page defines unweighted UniFrac. It is a phylogenetic dissimilarity between two microbial communities (samples). It uses a rooted tree with branch lengths and records, branch by branch, whether each community has descendants below the branch.

**Setting.** A rooted phylogeny on the taxa has branches $b = 1, \dots, B$ with lengths $l_b > 0$. For a community (sample) $i$ with taxon abundances at the leaves, let $p_{ib}$ be the proportion of individuals in sample $i$ that descend from branch $b$ (recursively: a leaf branch carries its leaf's abundance and an internal branch the sum over its child branches, normalized by the sample total). Write $\mathbf 1(p_{ib} > 0)$ for the indicator that equals $1$ if $p_{ib} > 0$ and $0$ otherwise.

**Definition.** For samples $i, j$, *Unweighted UniFrac*, the fraction of total branch length unique to one of the two communities, is
$$
d_u(i,j) = \frac{\sum_{b=1}^B l_b \,\bigl|\mathbf 1(p_{ib} > 0) - \mathbf 1(p_{jb} > 0)\bigr|}{\sum_{b=1}^B l_b}.
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

Unweighted UniFrac depends only on presence and absence. Since it is a sum over branches, the share of branch $b$ in $d_u$ is $l_b\,|\mathbf 1(p_{ib} > 0) - \mathbf 1(p_{jb} > 0)| \big/ \bigl(d_u(i,j)\sum_{b'} l_{b'}\bigr)$. A branch contributes to $d_u$ only if exactly one sample has descendants below it. This almost never holds for deep branches (branches with many descendants), because almost all samples share them. So unweighted UniFrac emphasizes shallow parts of the phylogeny. Real microbiome data show the effect starkly: in the source's antibiotic time course, branches with at most 9 descendants carry about 90% of unweighted UniFrac.

## Sources

- J. Fukuyama, "Emphasis on the deep or shallow parts of the tree provides a new characterization of phylogenetic distances", *Genome Biology* (2019), Background ('Unweighted Unifrac', Eq. (1)) and Methods Eq. (17). <https://doi.org/10.1186/s13059-019-1735-y> (PMC6599322)
