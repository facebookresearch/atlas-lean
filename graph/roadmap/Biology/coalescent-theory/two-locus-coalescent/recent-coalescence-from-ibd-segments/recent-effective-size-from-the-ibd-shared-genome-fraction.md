# Recent effective size from the IBD-shared genome fraction

Time is in generations. Fix a threshold $T > 0$.

**Coalescence before a threshold.** Let $T_2$ be the holding time of the [Kingman coalescent](../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md) of a pair, an exponential time with mean $1$, run in generations at constant effective size $N_e > 0$: one unit of coalescent time is $N_e$ generations, so the pairwise coalescence time at a site is $t = N_e T_2$. Then $t$ is exponential with mean $N_e$,

$$P(t \le T) = \int_0^T \frac{1}{N_e}e^{-s/N_e}\,ds = 1 - e^{-T/N_e},$$

and $P(N T_2 \le T) \sim T/N$ as $N \to \infty$.

**Unbiasedness of the shared fraction.** Let $\mu$ be any finite measure (a demographic model) under which the coalescence times $t_\gamma$ of a pair of haplotypes at the sites $\gamma$ of a finite nonempty set $\Gamma$ all have the same law $\nu$, and let $f_T = |\Gamma|^{-1}\sum_{\gamma\in\Gamma}\mathbf 1[t_\gamma < T]$ be the [IBD-shared fraction](../ibd-shared-fraction.md), the fraction of sites whose coalescence time is below $T$. Then

$$\int f_T\,d\mu = \nu\big((-\infty, T)\big),$$

and $\int f_T\,d\mu = \nu\big((-\infty, T]\big)$ when $\nu(\{T\}) = 0$. When $\mu$ is a probability measure, these say $\mathbb E[f_T] = P(t < T)$ and $\mathbb E[f_T] = P(t \le T)$.

**Estimator.** The same two identities hold for the [mean](../mean-ibdshared-fraction.md) $\bar f_T$ of $f_T$ over a finite nonempty set of sampled pairs, when the coalescence times of every sampled pair at every site of the finite nonempty set $\Gamma$ have the same law $\nu$ under $\mu$. The [aggregate recent effective size](../recent-effective-size-estimate.md) over the last $T$ generations is

$$\hat N_e = \frac{T}{\bar f_T},$$

with the convention $x/0 = 0$ (and $\bar f_T = 0$ when there are no pairs or no sites). It satisfies $T/\hat N_e = \bar f_T$ for every outcome, inverting $P(t \le T) \approx T/N_e$ at the observed fraction. Inverting the exact constant-size probability instead gives $T/(1 - e^{-T/N}) \sim N$ as $N \to \infty$.

**Age of a segment from its length.** For a segment of genetic length $l$ (in Morgans) and an age $g$ (in generations), the [likelihood of the age](../ibd-segment-age-likelihood.md) is $L(g) = 2g\,e^{-2lg}$, for real $l$ and $g$; for $l \ge 0$ it is the exponential density formula $r e^{-r l}$ with rate $r = 2g$, which for $g > 0$ is the density at $l$ of the exponential law with rate $2g$. For all real $l$ and $g$, $L'(g) = 2e^{-2lg}(1-2lg)$. For $l > 0$, $L(g) \le L(\hat g)$ for every real $g$, with equality only at $g = \hat g = 1/(2l)$: the maximum-likelihood age is $\hat g = 1/(2l)$. These statements are about the function $L$; how segments are sampled is not modelled.

## Sources

- J. Nait Saada, G. Kalantzis, D. Shyr, F. Cooper, M. Robinson, A. Gusev, P. F. Palamara, "Identity-by-descent detection across 487,409 British samples reveals fine scale population structure and ultra-rare variant associations", Nature Communications (2020), Methods ("Estimating the age of an IBD segment" and "Effective population size estimate"), <https://doi.org/10.1038/s41467-020-19588-x>.
