# Long sequences make statistical bins pure

This page asks what statistical binning does when every gene has a very long alignment under the GTR+MSC model. It compares the estimated gene trees, their bootstrap support and the bins that statistical binning forms with the true gene trees.

**Setting (GTR+MSC model).** Gene trees $t_1,\dots,t_p$ are sampled from a species tree $T_{sp}$ under the multispecies coalescent; each gene $i$ is equipped with its own GTR parameters $\theta_i$ (branch lengths and a $4\times 4$ substitution matrix), and an alignment $S_i$ evolves down $T_i = (t_i,\theta_i)$. The *estimated gene tree* of gene $i$ is the GTR maximum likelihood tree on $S_i$, with bootstrap support on each of its branches. The number of sites of an alignment is its sequence length, and $\epsilon < 1$ is an allowed failure probability.

**Statistical binning.** Given a bootstrap threshold $B < 1$, two estimated gene trees conflict if they disagree on a pair of branches both with bootstrap support above $B$. Genes are placed in bins by the source's heuristic: a gene joins an existing bin none of whose genes it conflicts with, and opens a new bin only if it conflicts with every existing bin, so that within each bin the estimated gene trees have no pairwise conflict.

**Theorem.** For every $\epsilon < 1$ and $B < 1$ there is a sequence length $L$ such that, if each gene has at least $L$ sites, then with probability at least $1-\epsilon$: every estimated gene tree has the true unrooted topology with all branches supported above $B$; every bin contains genes with the same estimated topology; and all genes with the same true topology share a bin.

## Depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

None.

## Expansion

ML under GTR is consistent, so for long enough alignments each gene tree is correct with high bootstrap support; when all trees have support above $B$, two genes are compatible exactly when their topologies coincide, so bins become topology classes.

## Sources

- M. S. Bayzid, S. Mirarab, B. Boussau, T. Warnow, "Weighted statistical binning: enabling statistically consistent genome-scale phylogenetic analyses", PLoS ONE 10(6) (2015) e0129183, Theorem 1, <https://doi.org/10.1371/journal.pone.0129183>, PMCID PMC4472720.
