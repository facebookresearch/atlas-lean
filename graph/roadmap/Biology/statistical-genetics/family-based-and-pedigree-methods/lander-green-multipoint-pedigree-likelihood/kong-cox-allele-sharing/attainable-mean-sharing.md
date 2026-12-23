# Attainable mean sharing in the linear and exponential models

Let $P_0$ be a no-linkage probability mass function on a finite set $V$ of inheritance
vectors. Let $Z:V\to\mathbb R$ be an allele-sharing score of mean zero and variance one
under $P_0$. Write $m$ and $M$ for its minimum and maximum on $H=\{v:P_0(v)>0\}$,
so $m<0<M$.

Compare the linear masses $P_\delta(v)=P_0(v)(1+\delta Z(v))$ with the exponential family

$$C(t)=\sum_{w\in V}P_0(w)e^{tZ(w)},\qquad Q_t(v)=\frac{P_0(v)e^{tZ(v)}}{C(t)}.$$

For every real $t$, including values outside the linear parameter interval, $C(t)>0$ and
$Q_t$ is a probability law with support exactly $H$. The two models have the following
ranges of mean scores:

- For the linear model the admissible parameters are $-1/M\le\delta\le -1/m$ and
  $\mathbb E_{P_\delta}Z=\delta$ throughout that closed interval.
- The map $t\mapsto\mathbb E_{Q_t}Z$ is strictly increasing from $\mathbb R$ onto $(m,M)$.

If $Z$ takes at least three distinct values on $H$, then $m<-1/M$ and $-1/m<M$:
the exponential model can attain means on both sides of the entire linear range.
If $Z$ takes just two values on $H$, then $m=-1/M$ and $M=-1/m$:
only the linear model attains the two extreme means.

## Depends on

- [Inheritance Vector](../inheritance-vector.md)
- [Normalized Score](normalized-score.md)
- [Linear Model](linear-model.md)
- [Log-partition function of an exponential family with base weights](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/log-partition-2.md)
- [Density of an exponential family with base weights](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/density-2.md)
- [Mean of the sufficient statistic](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/mean.md)

## Proof depends on

- [Loss of support at the lower endpoint of the linear model](support-at-lower-endpoint.md)
- [Negative range of the Kong–Cox linear allele-sharing parameter](../kong-cox-allele-sharing-lod-scores.md)
- [The linear model has total mass one](sum-linear-model.md)
- [Admissible range of `δ`](linear-model-nonneg.md)
- [The bound on `δ` is sharp](linear-model-neg-of-gt.md)
- [The density of an exponential family sums to one](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/sum-density.md)

## Expansion

Separate the range of the exponential mean (strict monotonicity and its two limits) from the
comparison with the linear endpoints, including the two-value equality case.

## Sources

- P. Margaritte-Jeannin, M.-C. Babron and F. Clerget-Darpoux, [*On the choice of linkage statistics*](https://pmc.ncbi.nlm.nih.gov/articles/PMC2367543/), BMC Proceedings 1, Suppl. 1 (2007), S102, Methods, “Linkage statistics”, third paragraph, for use of an exponential model and the null parameter zero only.
- The formulas use the [linear model](linear-model.md) with weight one and the [exponential density with base weights](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/density-2.md) with base $P_0$ and scalar statistic $Z$. The comparison of attainable means is derived here.
