# Local Metropolis step for a fixed genealogy neighbourhood

Use the fixed-parameter genealogy posterior for sequence data $D$ at the sampling value $\Theta_0$. Let $G$ be the current genealogy with sequence likelihood $P(D \mid G)>0$. Take a specified neighbourhood around an internal node with a parent. Three lineages enter the neighbourhood going back in time: the node's two children and the other child of its parent. They need not enter at the same time.

**Proposal.** Erase the interior of the neighbourhood, keeping the exterior of the tree fixed. Draw the replacement coalescences from the conditional Kingman coalescent at $\Theta_0$: the three lineages must merge with each other, not with outside lineages, and must have become one by the base of the neighbourhood. The coalescence probabilities take account of the lineage count in the whole tree. Given the new merger times, draw the merging pairs at random from the neighbourhood lineages present at those times. Call the resulting genealogy $G'$.

**Acceptance.** The rule of Kuhner, Yamato and Felsenstein uses the sequence probabilities on the two trees. With $r=P(D \mid G')/P(D \mid G)$, accept $G'$ with probability

$$
\begin{cases}
1 & \text{if } r \ge 1,\\
r & \text{if } r < 1.
\end{cases}
$$

Otherwise retain $G$.

## Depends on

- [Internal nodes of a labeled topology](../../../ranked-labeled-histories-of-coalescent-trees/internal-nodes.md)
- [Children of a node](../../../ranked-labeled-histories-of-coalescent-trees/children.md)
- [The Kingman genealogy prior in mutations per site](mutation-scaled-genealogy-prior.md)
- [Posterior density of a genealogy at a fixed population parameter](fixed-parameter-genealogy-posterior.md)
- [The genealogy-integrated likelihood and its kernels](coalescent-likelihood-kernel.md)
- [Site likelihood of a phylogenetic tree](../../../../phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/likelihood.md)

## Sources

- M. K. Kuhner, J. Yamato and J. Felsenstein, *Applications of Metropolis-Hastings genealogy sampling*, IMA Volumes in Mathematics and its Applications 87 (1997), 183–192, [authors' manuscript](https://felsenst.github.io/papers/ima/ima.tex), Methods (lines 168–215, local rearrangement and acceptance rule).
- J. Felsenstein, M. K. Kuhner, J. Yamato and P. Beerli, *Likelihoods on coalescents: a Monte Carlo sampling approach to inferring parameters from population samples of molecular data*, IMS Lecture Notes–Monograph Series 33 (1999), 163–185, [authors' manuscript](https://felsenst.github.io/papers/ims/ims.tex), §6 (lines 414–428, the three-lineage neighbourhood; lines 472–496, order of the likelihood ratio in the single-lineage example).
