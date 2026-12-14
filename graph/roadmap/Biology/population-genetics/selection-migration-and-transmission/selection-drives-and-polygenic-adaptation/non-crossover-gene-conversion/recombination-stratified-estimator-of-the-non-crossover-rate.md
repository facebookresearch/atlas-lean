# Recombination-stratified estimator of the non-crossover rate

**Target.** The [non-crossover rate](../../../../not-yet-classified/non-crossover-rate/nco-rate.md) $R$ is the probability that a base pair lies inside a non-crossover gene-conversion tract in one meiosis: for a probability law $\mu$ on pairs of a base pair and a meiosis, and the measurable event $E$ that the base pair lies in a tract of the meiosis, $R = \mu(E)$.

**Estimators.** The [naive estimate](../../../../not-yet-classified/non-crossover-rate/naive-estimate.md) for $n$ converted among $m$ informative sites is $n/m$. Take any finite index set of bins $b$, including the empty set, real weights $w_b$ and natural counts $n_b,m_b$. The **stratified estimate** is

$$\hat R = \sum_b w_b\,\frac{n_b}{m_b}.$$

A term with $m_b=0$ is $0$ and an empty sum is $0$. The definition does not require the weights to sum to $1$ or $n_b\le m_b$. In the survey, $n_b$ and $m_b$ count converted and informative sites in bin $b$, and $w_b$ is the fraction of the autosomes in that bin.

## Related topics

- [The non-crossover rate is the expected fraction of the genome converted](../../../../not-yet-classified/non-crossover-rate/nco-rate-prod-eq-integral-card.md): for a base pair uniform on a genome of $G > 0$ base pairs and independent of the meiosis, $R$ is the mean over meioses of the fraction of the genome converted; [it is $Nl/G$](../../../../not-yet-classified/non-crossover-rate/nco-rate-prod-eq-mul-div.md) when every meiosis has $N$ pairwise disjoint tracts of total length $Nl$.
- [The naive estimate is unbiased](../../../../not-yet-classified/non-crossover-rate/integral-naive-estimate.md) for $m > 0$ independent draws from $\mu$.
- [The stratified estimate is unbiased](../../../../not-yet-classified/non-crossover-rate/integral-stratified-estimate.md) when the bins are disjoint positive-mass measurable cells covering $\mu$-almost every point, with shares $w_b = \mu(\text{bin } b)$, every $m_b > 0$, and the informative sites of each bin are independent draws from $\mu$ conditioned on the bin, independent across bins. With this sampling law, [it is consistent](../../../../not-yet-classified/non-crossover-rate/tendsto-measure-abs-stratified-estimate.md), converging to $R$ in probability as every $m_b$ tends to infinity, whereas [the pooled estimate $\sum_b n_b / \sum_b m_b$ has mean $\sum_b (m_b/\sum_{b'} m_{b'})\,\mu(E \mid \text{bin } b)$](../../../../not-yet-classified/non-crossover-rate/integral-naive-estimate-sample-law.md), with both the estimate and its weights zero when the total count is zero.

## Sources

- A. L. Williams, G. Genovese, T. Dyer et al., "Non-crossover gene conversions show strong GC bias and unexpected clustering in humans", eLife 4 (2015) e04637, Results ("Rate of NCO events and their location in the two sexes" and "NCO gene conversion tract lengths"), <https://doi.org/10.7554/eLife.04637>.

The source applies this weighting to six recombination-rate bins from the HapMap2 map. The definition permits any finite set of bins and arbitrary real weights.
