# Copula mixture model and the irreproducible discovery rate

**Data.** Two replicate experiments each assign a significance score to the same $n$ candidate findings (peaks, binding sites, chromatin interactions), giving pairs $(x_{i,1}, x_{i,2})$, $i = 1,\dots,n$, in which larger scores mean stronger evidence. Only the ranks of the scores within each replicate are used.

**Model.** Each finding is *reproducible* with probability $\pi_1$ or *irreproducible* with probability $\pi_0 = 1 - \pi_1$, with latent label $K_i \in \{0,1\}$. Given the label, a latent pair $(z_{i,1}, z_{i,2})$ is drawn from

$$K_i = 1: \; \mathcal{N}\!\left(\begin{pmatrix}\mu\\ \mu\end{pmatrix}, \begin{pmatrix}\sigma^2 & \rho\sigma^2\\ \rho\sigma^2 & \sigma^2\end{pmatrix}\right), \qquad K_i = 0: \; \mathcal{N}\!\left(\begin{pmatrix}0\\ 0\end{pmatrix}, I_2\right),$$

with $\mu > 0$, $\sigma > 0$ and $0 < \rho \le 1$, so reproducible findings have high and correlated latent scores and irreproducible ones have low, independent scores. The observed scores are monotone transforms of the latent ones, $x_{i,r} = F_r^{-1}\bigl(G(z_{i,r})\bigr)$, where $G(z) = \pi_0\Phi(z) + \pi_1\Phi\bigl((z-\mu)/\sigma\bigr)$ is the latent marginal distribution and $F_r$ the unknown continuous marginal distribution of replicate $r$. The latent pair mixes two joint laws: one has independent coordinates, and the other is Gaussian with correlation $\rho$. The two laws have different marginals, so the copula of their mixture need not be the weighted sum of their copulas. The parameters are inputs to the definition below. Li et al. estimate them from ranks by alternating an EM step with an update of the pseudo-data (Section 2.2.3).

**Definitions.** For $0<\rho<1$, write $h_1,h_0$ for the component densities. The *local irreproducible discovery rate* of finding $i$ is the posterior probability that it is irreproducible,

$$\mathrm{idr}_i = \frac{\pi_0\, h_0(z_{i,1}, z_{i,2})}{\pi_0\, h_0(z_{i,1}, z_{i,2}) + \pi_1\, h_1(z_{i,1}, z_{i,2})}.$$

For $\rho=1$, the reproducible component is supported on the diagonal and has no density with respect to area measure. In this case use the posterior version $\mathrm{idr}_i=0$ on the diagonal and $\mathrm{idr}_i=1$ off it.

For a selected set $S$ of findings the *irreproducible discovery rate* is the average

$$\mathrm{IDR}(S) = \frac{1}{|S|}\sum_{i \in S}\mathrm{idr}_i ,$$

Set $\mathrm{IDR}(\varnothing)=0$. For independent findings, $\mathrm{IDR}(S)$ is the conditional expected fraction of irreproducible findings in $S$ given the latent pairs. A measurable selection rule whose selected set always has $\mathrm{IDR}(S)\le\alpha$ therefore keeps that expected fraction at most $\alpha$.

**Two-dimensional findings.** For interactions defined by two genomic anchors, the findings are the pairs of a [resolved correspondence](../matching-genomic-interactions-between-replicates/is-resolved-correspondence.md) between the interactions of the two replicates, and their paired scores enter the same copula mixture model.

## Remarks

Because the model is specified through ranks and a copula, it is invariant to any monotone rescaling of the scores in each replicate, so replicates scored on different scales can be compared. The mixture formalizes the empirical pattern that the top findings of two replicates are consistent while the bulk below some point are not: in the latent space the reproducible component is a correlated elongated cloud, the irreproducible one a round cloud near the origin. The local rate $\mathrm{idr}_i$ is Bayes' rule for the label, and the average over the selected set is the expected proportion of irreproducible findings in it, by linearity of expectation.

## Sources

- K. Krismer, Y. Guo and D. K. Gifford, "IDR2D identifies reproducible genomic interactions", Nucleic Acids Research (2020), introduction (IDR as a copula mixture with one reproducible and one irreproducible component; a finding's IDR as the probability of belonging to the irreproducible component), Figure 1C–D and Eq. (1) (two-dimensional correspondence and ambiguity resolution), <https://doi.org/10.1093/nar/gkaa030>, PMCID PMC7102997.
- Q. Li, J. B. Brown, H. Huang and P. J. Bickel, "Measuring reproducibility of high-throughput experiments", Annals of Applied Statistics 5 (2011), 1752–1779, <https://doi.org/10.1214/11-AOAS466>, Section 2.2.2 and the paragraph after (2.8) (the copula mixture model and its contrast with a mixture of copulas), Section 2.2.3 (fitting), Section 2.3, (2.9)–(2.10) and the step-up paragraph (local idr and IDR).
