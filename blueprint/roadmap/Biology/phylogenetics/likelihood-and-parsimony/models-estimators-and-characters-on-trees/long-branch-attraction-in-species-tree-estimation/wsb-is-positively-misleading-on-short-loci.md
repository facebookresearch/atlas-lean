# WSB* is positively misleading on short loci

This page asks whether the WSB* pipeline, a variant of weighted statistical binning that first discards poorly supported gene trees, followed by a reasonable summary method, recovers the species tree under the MSC+CFN model when every locus has a bounded number $L$ of sites.

Under the MSC+CFN model (gene trees from the multispecies coalescent, $L$ binary sites per locus under the CFN model), each locus evolves independently on a random gene tree drawn from the multispecies coalescent on a species tree. The species tree has a topology, branch lengths in coalescent units and, on each branch $e$, a parameter $\theta_e = 2N_e\mu_e$, where $N_e$ is the effective population size and $\mu_e$ the mutation rate of $e$. Going back in time, lineages in branch $e$ coalesce at rate $2/\theta_e$. The sites of a locus then evolve down its gene tree under the CFN model, the symmetric two-state model in which a branch of length $\lambda$ changes the state with probability $\frac{1}{2}(1-e^{-2\lambda})$.

A *summary method* estimates the species tree from one estimated gene tree per locus. The estimated gene tree of a locus is its maximum likelihood tree; when several topologies have the best likelihood (for instance, a locus whose sites are all constant ties all three quartet topologies), one of them is chosen uniformly at random. A summary method $\mathcal{A}$ is *reasonable* if, on four taxa, as the number of loci $m$ grows, with probability tending to $1$ its output $\mathcal{A}(\mathcal T_1,\dots,\mathcal T_m)$ is the quartet topology that appears most frequently among the input gene trees $\mathcal T_1,\dots,\mathcal T_m$, ties broken uniformly at random (an asymptotic property; the source cites ASTRAL and BUCKy as reasonable).

In weighted statistical binning (WSB), each locus has an estimated gene tree with bootstrap support on its edges, and loci are grouped into bins of mutually compatible gene trees, where two gene trees are incompatible if they have conflicting edges each with bootstrap support above a threshold $B$; a supergene tree is computed by fully partitioned maximum likelihood on each bin and replicated by the bin size before summarization. The WSB* pipeline first discards every gene tree that has no internal edge with bootstrap support above $B$ and then runs WSB on the remaining gene trees. A pipeline is *positively misleading* if, as the number of loci $m \to \infty$, its output topology is unique and differs from the true species tree with probability tending to $1$.

**Theorem.** For every reasonable summary method $\mathcal{A}$ and every $L \in \mathbb{N}$ there are $B < 1$ and a species tree such that the WSB* pipeline (binning variant) with support threshold $B$ followed by $\mathcal{A}$ is positively misleading.

## Expansion

On short loci the maximum likelihood gene tree of a four-taxon locus in the Felsenstein zone is the long-branch-attraction quartet more often than the true one, so its frequency dominates among the gene trees and any method returning the dominant quartet fails. Binning does not repair this: the newly computed supergene trees have the same distribution as maximum likelihood trees on the original saturated genes, so the bias is preserved.

## Sources

- Sebastien Roch, Michael Nute and Tandy Warnow, *Long-branch attraction in species tree estimation: inconsistency of partitioned likelihood and topology-based summary methods*, arXiv:1803.02800, Theorem 4 (Inconsistency of WSB pipeline followed by reasonable summary method, WSB* variant). <https://doi.org/10.48550/arXiv.1803.02800> Published version: Systematic Biology 68 (2018) 281–297, <https://doi.org/10.1093/sysbio/syy061>.
