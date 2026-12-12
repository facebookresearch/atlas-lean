# Partitioned pangenome graphs

The gene families of a prokaryotic species can be split into a persistent genome (present in almost all strains), a cloud genome (rare families) and one or more shell genomes (intermediate frequency). A statistical partition treats each family's presence/absence pattern across genomes as a draw from a multivariate Bernoulli mixture, and smooths the assignment with a hidden Markov random field on the pangenome graph, whose nodes are gene families and whose edges join families that are genomic neighbours.

- [Hidden Markov random field on a pangenome graph](hidden-markov-random-field-on-a-pangenome-graph.md)

## The multivariate Bernoulli mixture

Following Gautreau et al. (2020), the data are the [presence/absence matrix of gene families](../../presence-absence.md): one row per gene family, with the genomes as coordinates, and an [entry](../../presence-absence-eq-true-iff.md) equal to $1$ exactly when the family has a member in the genome. The [parameters](../../params.md) are $K \ge 3$ mixing proportions $\pi_k$, binary centroids $\mu_k$ and dispersions $\epsilon_{kj} \in [0, \tfrac12]$; by default the dispersions are [shared within each partition](../../shared-dispersion.md).

The model has three layers.

1. Each component is a [centroid–dispersion multivariate Bernoulli law](../../../../../../Probability/distributions/discrete/bernoulli-and-two-point-distributions/centroid-bernoulli.md) on the genomes, whose coordinates are [independent](../../../../../../Probability/distributions/discrete/bernoulli-and-two-point-distributions/i-indep-fun-centroid-bernoulli.md): coordinate $j$ differs from $\mu_{kj}$ with probability $\epsilon_{kj}$ ([presence probability of one coordinate](../../../../../../Probability/distributions/discrete/bernoulli-and-two-point-distributions/centroid-bernoulli-real-eval-eq-true.md)). Equivalently, [the joint weight of partition $k$ and a pattern is $\pi_k$ times a product of Bernoulli probabilities](../../joint-eq-bern-pmf.md), with success probability $1-\epsilon_{kj}$ where $\mu_{kj}=1$ and $\epsilon_{kj}$ where $\mu_{kj}=0$, and [every product of Bernoulli laws has this form](../../../../../../Probability/distributions/discrete/bernoulli-and-two-point-distributions/exists-centroid-bernoulli-eq.md).
2. The [law of a presence/absence pattern](../../law.md) is the mixture of these components with the weights $\pi_k$.
3. The [law of the presence/absence matrix](../../matrix-law.md) makes the rows independent, each with that law.

Consequences:

- The [probability of a pattern](../../law-real-singleton.md) is the mixture formula

    $$P(X_i = x) = \sum_{k=1}^{K} \pi_k \prod_{j=1}^{N} \epsilon_{kj}^{|x_j - \mu_{kj}|}\,(1 - \epsilon_{kj})^{1 - |x_j - \mu_{kj}|},$$

    and the [probability of a presence/absence matrix](../../matrix-law-real-singleton.md) is the product of these probabilities over its rows.
- When every dispersion is at most $\tfrac12$, the [centroid is a most probable pattern](../../../../../../Probability/distributions/discrete/bernoulli-and-two-point-distributions/centroid-bernoulli-weight-le-centroid.md) of its component.
- The posterior membership probabilities are [the conditional probabilities of the partition given the pattern](../../posterior-eq-div.md) under the joint law of the partition and the pattern.

The only identifiability result here concerns a single component: two centroid–dispersion laws whose dispersions are all strictly below $\tfrac12$ [are equal exactly when their centroids and dispersions are](../../../../../../Probability/distributions/discrete/bernoulli-and-two-point-distributions/centroid-bernoulli-inj.md). No page here proves that the mixture determines its parameters, and the source states no identifiability result for the mixture.

## Fitting

Gautreau et al. fit the mixture by expectation–maximization. In their words (PLoS Comput. Biol. 16(3), e1007732, Materials and Methods):

- "A first approach for partitioning the data relies on a multivariate Bernoulli Mixture Model (BMM) estimated through the Expectation-Maximization (EM) algorithm [44] (named the BinEM method)." (p. 17)
- "The parameters of this model, as well as corresponding partitions, are estimated by the EM algorithm. To speed up the computation of the EM algorithm, a heuristic is used to initialize the BMM parameters in order to converge to a relevant partitioning using fewer EM-steps. This heuristic consists in setting πk with equiprobable proportions equal to 1/K while the ϵkj and μkj parameters are initialized triangularly." (p. 18)
- "once the NEM parameters are optimized, the method automatically assigns the gene families to their most probable partition zi according to the model if their estimated posterior probability is above 0.5. If no partition can be assigned in this way, then the gene family is assigned to the shell (partition with intermediate frequency)." (p. 18, "Partitioning of the P/A matrix")
- "the algorithm runs multiple partitionings with increasing values of K. After a few steps of the EM algorithm (10 steps by default), the Integrated Completed Likelihood (ICL) [45] is computed for each K. The ICL corresponds to the Bayesian Information Criterion (BIC) [46] penalized by the estimated mean entropy" (p. 18, "Selection of the optimal number of partitions (K)")

The heuristic's [weights](../../init-weight.md), [step](../../init-step.md), [centroids](../../init-centroid.md) and [dispersions](../../init-dispersion.md) are the triangular initialization. Each family is then assigned to a partition from its posterior membership probabilities by the [assignment rule](../../assign.md): to the partition whose probability exceeds $\tfrac12$ [when there is one](../../assign-eq-some-iff.md), and to the shell [when there is none](../../assign-eq-none-iff.md). The number of partitions is chosen with the [model-selection criterion](../../icl-criterion.md), the integrated completed likelihood built on the [BIC of the fit](../../bic-criterion.md). The criterion is [the BIC minus the posterior entropy](../../icl-criterion-eq-bic-criterion-sub-post.md) ([written out](../../icl-criterion-eq.md)), so it is [at most the BIC](../../icl-criterion-le-bic-criterion.md).

## Remarks

The source's claims beyond the statement above. Gautreau et al. label the partitions by position: "two of the partitions will correspond to the persistent and cloud genome and a number of K − 2 partitions will correspond to the shell genome" (p. 17), and "An interesting consequence of this initialization is that the persistent genome will be the first partition (k = 1) while the cloud genome will correspond to the last partition (k = K). This particular initialization solves the classical label switching problem in our context." (p. 18). The label-switching claim is asserted without proof.

## Sources

- G. Gautreau, A. Bazin, M. Gachet, et al., "PPanGGOLiN: depicting microbial diversity via a partitioned pangenome graph", PLoS Computational Biology 16(3) (2020), e1007732, Materials and Methods ("Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", "Partitioning of the P/A matrix", "Selection of the optimal number of partitions (K)", pp. 17–19), <https://doi.org/10.1371/journal.pcbi.1007732> (PMC7108747).
