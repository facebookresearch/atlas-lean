# Partitioned pangenome graphs

The gene families of a prokaryotic species can be split into a persistent genome (present in almost all strains), a cloud genome (rare families) and one or more shell genomes (intermediate frequency). A statistical partition treats each family's presence/absence pattern across genomes as a draw from a multivariate Bernoulli mixture, and smooths the assignment with a hidden Markov random field on the pangenome graph, whose nodes are gene families and whose edges join families that are genomic neighbours.

- [Hidden Markov random field on a pangenome graph](hidden-markov-random-field-on-a-pangenome-graph.md)

## The multivariate Bernoulli mixture

Following Gautreau et al. (2020), the data are the [presence/absence matrix of gene families](../../presence-absence.md): one row per gene family, with the genomes as coordinates, and an [entry](../../presence-absence-eq-true-iff.md) equal to $1$ exactly when the family has a member in the genome. The [parameters](../../params.md) are $K \ge 3$ mixing proportions $\pi_k$, binary centroids $\mu_k$ and dispersions $\epsilon_{kj} \in [0, \tfrac12]$; by default the dispersions are [shared within each partition](../../shared-dispersion.md).

The model has three layers.

1. Each component is a [centroid–dispersion multivariate Bernoulli law](../../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/centroid-bernoulli.md) on the genomes, whose coordinates are [independent](../../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/i-indep-fun-centroid-bernoulli.md): coordinate $j$ differs from $\mu_{kj}$ with probability $\epsilon_{kj}$ ([presence probability of one coordinate](../../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/centroid-bernoulli-real-eval-eq-true.md)). Equivalently, [the joint weight of partition $k$ and a pattern is $\pi_k$ times a product of Bernoulli probabilities](../../joint-eq-bern-pmf.md), with success probability $1-\epsilon_{kj}$ where $\mu_{kj}=1$ and $\epsilon_{kj}$ where $\mu_{kj}=0$, and [every product of Bernoulli laws has this form](../../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/exists-centroid-bernoulli-eq.md).
2. The [law of a presence/absence pattern](../../law.md) is the mixture of these components with the weights $\pi_k$.
3. The [law of the presence/absence matrix](../../matrix-law.md) makes the rows independent, each with that law.

Consequences:

- The [probability of a pattern](../../law-real-singleton.md) is the mixture formula

    $$P(X_i = x) = \sum_{k=1}^{K} \pi_k \prod_{j=1}^{N} \epsilon_{kj}^{|x_j - \mu_{kj}|}\,(1 - \epsilon_{kj})^{1 - |x_j - \mu_{kj}|},$$

    and the [probability of a presence/absence matrix](../../matrix-law-real-singleton.md) is the product of these probabilities over its rows.
- When every dispersion is at most $\tfrac12$, the [centroid is a most probable pattern](../../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/centroid-bernoulli-weight-le-centroid.md) of its component.
- The posterior membership probabilities are [the conditional probabilities of the partition given the pattern](../../posterior-eq-div.md) under the joint law of the partition and the pattern, for every pattern of positive probability. A pattern can have probability zero, since every component may be deterministic.

The only identifiability result here concerns a single component: two centroid–dispersion laws whose dispersions are all strictly below $\tfrac12$ [are equal exactly when their centroids and dispersions are](../../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/centroid-bernoulli-inj.md). No page here proves that the mixture determines its parameters, and the source states no identifiability result for the mixture.

## Fitting

The authors fit the mixture by expectation–maximization (EM), their BinEM method. For the ordinary mixture with free dispersions and a nonempty sample, the E-step gives the posterior memberships when the observed rows have positive probability. In the M-step the new mixing proportion is the mean membership of the component. For a component of positive total membership, each new centroid bit is a majority bit of its column, weighted by the memberships (either bit in a tie), and the new dispersion is the weighted fraction of the column that disagrees with that bit.

The authors label the partitions by position: partition $1$ is the persistent genome, partition $K$ the cloud genome, and the other $K-2$ partitions are the shell. They present this as a consequence of the initialization below and say that it solves the label switching problem in their setting; they give no proof, and this does not establish mixture identifiability (Gautreau et al. 2020, Materials and Methods, pp. 17–18).

The source's [weights](../../init-weight.md), [step](../../init-step.md), [centroids](../../init-centroid.md) and [dispersions](../../init-dispersion.md) are its triangular initialization of EM, a heuristic meant to reach a relevant partition in fewer EM steps. With at least one genome, this raw start is not in the parameter space above: some middle partition starts with dispersion $1$ in every genome, not at most $\tfrac12$, for $K = 3$ the second one. Labelling the partitions by their centroids, persistent if all ones, cloud if all zeros and shell otherwise, differs from labelling them by position. For $K = 4$ and at least one genome, the initial centroids are all ones for partitions $1$ and $2$ and all zeros for partitions $3$ and $4$, so none is shell by its centroid, while partitions $2$ and $3$ are the shell by position.

The [assignment rule](../../assign.md) puts a family into the partition whose membership probability exceeds $\tfrac12$ [when there is one](../../assign-eq-some-iff.md), and into the shell [when there is none](../../assign-eq-none-iff.md). The source applies it after fitting the [neighbourhood model](hidden-markov-random-field-on-a-pangenome-graph.md) (NEM), to the memberships estimated there. For a pattern of positive probability the plain mixture also gives posterior memberships to which the same rule can be applied; the two assignments can differ, since the neighbourhood model weighs in the partitions of the neighbours.

The number of partitions is chosen with the [model-selection criterion](../../icl-criterion.md), the integrated completed likelihood of Biernacki, Celeux and Govaert, built on the [BIC of the fit](../../bic-criterion.md). The criterion is [the BIC minus the posterior entropy](../../icl-criterion-eq-bic-criterion-sub-post.md) ([written out](../../icl-criterion-eq.md)), so it is [at most the BIC](../../icl-criterion-le-bic-criterion.md). The source describes a penalty by the estimated mean entropy. The formula here uses the total posterior entropy: it adds the sum of $t \log t$ over rows and partitions, where $t$ is the membership probability and terms with $t = 0$ are left out. Subtracting that sum instead would reward uncertainty, not penalize it. To choose $K$, Gautreau et al. (p. 18) fit the mixture for increasing values of $K$ and compute the criterion for each after a few EM steps, ten by default. This is their reported practice, not a convergence guarantee.

## Sources

- G. Gautreau, A. Bazin, M. Gachet, et al., "PPanGGOLiN: depicting microbial diversity via a partitioned pangenome graph", PLoS Computational Biology 16(3) (2020), e1007732, Materials and Methods ("Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", "Partitioning of the P/A matrix", "Selection of the optimal number of partitions (K)", pp. 17–19), <https://doi.org/10.1371/journal.pcbi.1007732> (PMC7108747).
