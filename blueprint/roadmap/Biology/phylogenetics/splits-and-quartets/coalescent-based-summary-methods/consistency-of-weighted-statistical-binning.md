# Consistency of weighted statistical binning

This page asks whether a phylogenomic pipeline that estimates gene trees by GTR maximum likelihood, re-estimates them by weighted statistical binning and summarizes them with a coalescent-based summary method recovers the species tree under the GTR+MSC model.

**Setting (GTR+MSC model).** Gene trees $t_1,\dots,t_p$ are sampled from a species tree $T_{sp}$ under the multispecies coalescent; each gene $i$ is equipped with its own GTR parameters $\theta_i$ (branch lengths and a $4\times 4$ substitution matrix), and an alignment $S_i$ of $k$ sites evolves down $T_i = (t_i,\theta_i)$. A *phylogenomic pipeline* is statistically consistent if its species-tree estimate converges in probability to $T_{sp}$ as both $p \to \infty$ and $k \to \infty$. A *coalescent-based summary method* is one that converges in probability to $T_{sp}$ as the number of true gene trees sampled from the multispecies coalescent grows.

**Statistical binning.** Given a bootstrap threshold $B < 1$, two estimated gene trees conflict if they disagree on a pair of branches both with bootstrap support above $B$. Genes are placed in bins by the source's heuristic: a gene joins an existing bin none of whose genes it conflicts with, and opens a new bin only if it conflicts with every existing bin, so that within each bin the estimated gene trees have no pairwise conflict; each bin is concatenated into a supergene and a supergene tree is estimated by fully partitioned GTR maximum likelihood. *Weighted* binning replicates each supergene tree as many times as there are genes in its bin, and passes these trees to the summary method.

**Theorem.** The pipeline GTR maximum likelihood gene trees $\to$ weighted statistical binning $\to$ coalescent-based summary method is statistically consistent under the GTR+MSC model.

## Depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [Long sequences make statistical bins pure](long-sequences-make-statistical-bins-pure.md)

## Expansion

For long enough alignments the bins are topology classes. A partitioned ML analysis of alignments that share an optimal topology returns that topology, so each supergene tree equals the common true gene tree. Weighted binning then reproduces the multiset of true gene trees exactly, and the summary method's own consistency finishes the proof.

## Sources

- M. S. Bayzid, S. Mirarab, B. Boussau, T. Warnow, "Weighted statistical binning: enabling statistically consistent genome-scale phylogenetic analyses", PLoS ONE 10(6) (2015) e0129183, Theorem 2, <https://doi.org/10.1371/journal.pone.0129183>, PMCID PMC4472720.
