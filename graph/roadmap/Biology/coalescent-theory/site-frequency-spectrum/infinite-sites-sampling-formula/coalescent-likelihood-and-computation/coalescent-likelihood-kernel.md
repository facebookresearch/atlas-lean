# The genealogy-integrated likelihood and its kernels

For a sample of $n\ge 1$ chromosomes, let $H$ be the history of coalescences and mutations back to the most recent common ancestor. Write $P_\theta$ for its law under the coalescent with mutation at parameter $\theta$ and $q_\theta(D_n\mid H)$ for the [conditional probability of the ordered sample](ordered-sample-given-history.md) $D_n$. The likelihood of $\theta$ for the observed data is the marginal probability in equation (6.7.4):

$$
L(\theta)=q_\theta(D_n)=\int q_\theta(D_n\mid H)\,P_\theta(dH).
$$

For sequence data $D$ conditional on a tree with topology $\Lambda$ and times $T$, suppose the $s$ sites evolve independently given the tree. The data factor in equation (9.4.1) is the [product of the site likelihoods](../../../../phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/sum-prod-site-weight-eq-prod-likelihood.md), each evaluated by [peeling](../../../../phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/likelihood-eq-sum-prune.md):

$$
P(D\mid\Lambda,T)=\prod_{i=1}^s L_i,
$$

where $L_i$ is the likelihood of column $i$ on that tree.

## Depends on

- [The ordered sample given a mutation history](ordered-sample-given-history.md)
- [Site likelihood of a phylogenetic tree](../../../../phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/likelihood.md)

## Proof depends on

- [The site likelihood by pruning](../../../../phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/likelihood-eq-sum-prune.md)
- [Likelihood of independent sites is the product of site likelihoods](../../../../phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/sum-prod-site-weight-eq-prod-likelihood.md)

## Expansion

1. The measurable spaces of unmarked genealogies and mutation histories, and their laws as [Markov kernels](../../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md) in the model parameters. The [Kingman genealogy law](../../pairwise-differences-under-poisson-mutation/kingman-genealogy-measure.md) and [marked Kingman model with branch counts](../../pairwise-differences-under-poisson-mutation/kingman-tree-mutation-measure.md) give concrete cases.
2. The data kernels for the two observation models, including which information about sample order a mutation history retains and how the site probabilities depend on the tree and mutation parameters.
3. The [kernel composition](../../../../../Probability/kernels/the-integral-formula-for-kernel-composition/averaging-a-second-transition-over-the-first.md) for the likelihood when the data kernel takes both the parameter and the history as inputs, measurability in $\theta$ and normalisation over data sets.
4. The conditions for a [joint law](../../../../../Probability/kernels/joint-kernels-from-sequential-transitions/the-section-formula-for-a-joint-transition.md) with a size history only in the genealogy factor and a mutation rate only in the data factor, and the corresponding factorisation when the history already includes mutations.

## Sources

- S. Tavaré, Ancestral inference in population genetics, in *Lectures on Probability Theory and Statistics*, Lecture Notes in Math. 1837, Springer, 2004, 1–188, Sections 6.7 (equations (6.7.2), (6.7.4), (6.7.5)) and 9.4 (equation (9.4.1)).
