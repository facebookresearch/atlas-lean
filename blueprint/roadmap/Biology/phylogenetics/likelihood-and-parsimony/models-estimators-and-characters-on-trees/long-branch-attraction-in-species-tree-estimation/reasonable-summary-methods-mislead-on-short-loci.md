# Reasonable summary methods mislead on short loci

This page asks whether a reasonable topology-based summary method, applied to maximum likelihood gene trees, can recover the species tree under the MSC+CFN model when every locus has a bounded number $L$ of sites and only the number of loci grows.

Under the MSC+CFN model (gene trees from the multispecies coalescent, $L$ binary sites per locus under the CFN model), each locus evolves independently on a random gene tree drawn from the multispecies coalescent on a species tree. The species tree has a topology, branch lengths in coalescent units and, on each branch $e$, a parameter $\theta_e = 2N_e\mu_e$, where $N_e$ is the effective population size and $\mu_e$ the mutation rate of $e$. Going back in time, lineages in branch $e$ coalesce at rate $2/\theta_e$. The sites of a locus then evolve down its gene tree under the CFN model, the symmetric two-state model in which a branch of length $\lambda$ changes the state with probability $\frac{1}{2}(1-e^{-2\lambda})$.

A *summary method* estimates the species tree from one estimated gene tree per locus. The estimated gene tree of a locus is its maximum likelihood tree; when several topologies have the best likelihood (for instance, a locus whose sites are all constant ties all three quartet topologies), one of them is chosen uniformly at random. A summary method $\mathcal{A}$ is *reasonable* if, on four taxa, as the number of loci $m$ grows, with probability tending to $1$ its output $\mathcal{A}(\mathcal T_1,\dots,\mathcal T_m)$ is the quartet topology that appears most frequently among the input gene trees $\mathcal T_1,\dots,\mathcal T_m$, ties broken uniformly at random (an asymptotic property; the source cites ASTRAL and BUCKy as reasonable).

**Theorem.** For every reasonable summary method $\mathcal{A}$ and every locus length $L \in \mathbb{N}$ there is a species tree (topology, branch lengths and mutation rates) such that $\mathcal{A}$ applied to maximum likelihood gene trees is positively misleading: as the number of loci $m \to \infty$ its output topology is unique and differs from the true species tree with probability tending to $1$.

## Expansion

On short loci the maximum likelihood gene tree of a four-taxon locus in the Felsenstein zone is the long-branch-attraction quartet more often than the true one, so its frequency dominates among the gene trees and any method returning the dominant quartet fails. This mirrors the [partitioned likelihood failure](inconsistency-of-fully-partitioned-maximum-likelihood-under-the-multispecies-coalescent.md), and shows that consistency of summary methods under the coalescent requires gene-tree estimation error to vanish.

## Sources

- Sebastien Roch, Michael Nute and Tandy Warnow, *Long-branch attraction in species tree estimation: inconsistency of partitioned likelihood and topology-based summary methods*, arXiv:1803.02800, Theorem 2 (Inconsistency of reasonable summary methods). <https://doi.org/10.48550/arXiv.1803.02800> Published version: Systematic Biology 68 (2018) 281–297, <https://doi.org/10.1093/sysbio/syy061>.
