# Monte Carlo phylogenetic bootstrap support

Fix a tree estimator $\mathrm{est}$ (a map from alignments of $m$ sites on a taxon set $X$ to trees on $X$), an alignment $M$ with columns $M_1,\dots,M_m$, and a split $\sigma$ of $X$. A bootstrap replicate is an alignment $M^*=(M_{J_1},\dots,M_{J_m})$ whose column indices $J_1,\dots,J_m$ are drawn independently and uniformly from $\{1,\dots,m\}$, that is, columns resampled with replacement from the empirical column law. With $B$ independent replicates $M^{*1},\dots,M^{*B}$, the **Monte Carlo bootstrap support** of $\sigma$ is

$$\widehat s_B(\sigma)=\frac1B\sum_{b=1}^B\bigl[\sigma\text{ is a split of }\mathrm{est}(M^{*b})\bigr].$$

Conditionally on $M$, it is an unbiased Monte Carlo estimate of the ideal support $s(\sigma)=P^*\bigl(\sigma\text{ is a split of }\mathrm{est}(M^*)\bigr)$, the fraction of the $m^m$ resamplings whose estimated tree contains $\sigma$ (the [bootstrap support](../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/bootstrap-support.md) of the split), and $\widehat s_B(\sigma)\to s(\sigma)$ almost surely as $B\to\infty$. The limit $s(\sigma)$ is a conditional probability given the observed alignment; without further assumptions it is neither a p-value for a hypothesis about $\sigma$ nor a posterior probability of $\sigma$. Resampling single columns treats sites as independent and ignores linkage among sites.

For a one-column alignment ($m=1$) every replicate equals $M$, so $\widehat s_B(\sigma)=s(\sigma)\in\{0,1\}$ for every $B$.

## Depends on

- [Bootstrap support](../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/bootstrap-support.md)

## Proof depends on

- [The Monte Carlo estimator is consistent](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/tendsto-mc-estimate.md)
- [Exact bootstrap event probabilities and unbiased Monte Carlo frequencies](../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-event-probability-and-unbiased-frequency.md)
- [Uniform almost sure convergence of bootstrap event frequencies for fixed data](../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/uniform-convergence-of-bootstrap-event-frequencies.md)

## Expansion

- The correspondence between unrooted splits and clusters relative to a reference taxon in the exact support count.
- A null model with an explicit failure of p-value calibration for the support of a true split.
- A block-bootstrap definition of support for linked sites.

## Sources

- J. Felsenstein, *Confidence limits on phylogenies: an approach using the bootstrap*, Evolution 39 (1985), 783–791 (phylogenetic bootstrap).
