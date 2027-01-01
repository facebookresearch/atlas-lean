# Mass at infinity, density and mean of the pairwise coalescence time under a variable population size

With a positive relative size $\eta$ whose reciprocal is locally integrable on $[0, \infty)$, and clock $R(t) = \int_0^t \eta(s)^{-1}\, ds$, the [cumulative coalescence intensity](cum-rate.md) $R_\eta$, as in the variable-size coalescent (the linked inverse-instantaneous-coalescence-rate page writes $R$ for the survival function instead; here $R$ is the clock and the survival function is $e^{-R}$), the coalescence time $T_2$ of two lineages satisfies $P(T_2 > t) = e^{-R(t)}$ for all $t \ge 0$, and its hazard rate $f(t)/P(T_2 > t)$, with the density $f$ below, is $1/\eta(t)$ for almost every $t \ge 0$. When $R(\infty) = \infty$, $T_2$ is almost surely finite and absolutely continuous, and its [inverse instantaneous coalescence rate](../../inverse-instantaneous-coalescence-rate/iicr-of-a-pairwise-coalescence-time.md) equals $\eta$ almost everywhere; when $R(\infty) < \infty$, the law of $T_2$ is defective and that definition does not apply. Allowing $R(\infty) < \infty$: $P(T_2 = \infty) = e^{-R(\infty)}$, which is positive exactly when $R(\infty) < \infty$; $T_2$ has the subprobability density $f(t) = \eta(t)^{-1}e^{-R(t)}$ on $[0, \infty)$ (for almost every $t$), whose total mass is $P(T_2 < \infty) = 1 - e^{-R(\infty)}$; when $R(\infty) < \infty$, the law of $T_2$ conditional on $\{T_2 < \infty\}$ has the probability density $f(t)/(1 - e^{-R(\infty)})$ and hazard rate $f(t)/(e^{-R(t)} - e^{-R(\infty)})$; and $E[T_2] = \int_0^\infty e^{-R(t)}\, dt$, finite or infinite (Griffiths and Tavaré 1994; Bhaskar and Song 2014, where the pair coalescence rate is $1/\eta(t)$ and eq. (1) gives the density of the first coalescence).

## Depends on

- [Inverse instantaneous coalescence rate of a pairwise coalescence time](../../inverse-instantaneous-coalescence-rate/iicr-of-a-pairwise-coalescence-time.md)
- [Cumulative coalescence intensity](cum-rate.md)
- [Event density at rate $1/\eta$ with starting time zero](../../../../Probability/nonparametric-survival/reliability-and-monitoring/event-density.md)

## Proof depends on

- [Survival-integral form of the first-coalescence quantity $c_m$](first-coal-mean-eq-integral.md)
- [Variable-size coalescent clock and the probability that two lineages never coalesce](deterministic-coalescent-time-change.md)
- [Survival function and extended mean of the first coalescence time at $m = 2$](first-coalescence-time-under-variable-size.md)
- [Survival event of the first point under a deterministic time change](../../../../Probability/point-processes/cox-processes-and-survival-hazards/of-real-lt-cox-first-point-iff.md)
- [Distribution function of the unit-rate exponential clock](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)
- [Integral of the event density over a finite time interval](../../../../Probability/nonparametric-survival/reliability-and-monitoring/integral-mul-exp-neg-integral.md)
- [Conditional measure as a normalized restriction to an event of positive probability](../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/cond-eq-with-density-indicator.md)
- [Hazard rate of a measure with a density on $\mathbb{R}$](../../../../Probability/nonparametric-survival/survival-regression-and-large-sample-theory/counting-processes-and-compensators/part-02/hazard-measure-with-density.md)

## Expansion

1. The generalized-inverse representation $T_2 = R^{-1}(E)$ with $E \sim \mathrm{Exp}(1)$ when $R(\infty) < \infty$, including $T_2 = \infty$ for $E \ge R(\infty)$. Here $R^{-1}(e) = \inf\{t \ge 0 : R(t) \ge e\}$ with $\inf \emptyset = \infty$.
2. The subprobability density $f$ of the finite part of the law of $T_2$ and its total mass $1 - e^{-R(\infty)}$.
3. The density and hazard rate conditional on $T_2 < \infty$ when $R(\infty) < \infty$.

## Sources

- Original result: R. C. Griffiths and S. Tavaré, Sampling theory for neutral alleles in a varying environment, Philos. Trans. R. Soc. Lond. B 344 (1994), 403–410. <https://doi.org/10.1098/rstb.1994.0079> The statement follows Bhaskar and Song (2014), eq. (1) with $m = 2$.
- O. Mazet, W. Rodríguez, S. Grusea, S. Boitard and L. Chikhi, "On the importance of being structured: instantaneous coalescence rates and human evolution--lessons for ancestral population size inference?", Heredity 116 (2016), 362–371, Materials and methods, Equation (4), for the inverse instantaneous coalescence rate of a population with a size history. <https://doi.org/10.1038/hdy.2015.104>
- A. Bhaskar and Y. S. Song, Descartes' rule of signs and the identifiability of population demographic models from genomic variation data, Ann. Statist. 42 (2014), 2469–2493, eqs. (1) and (3). <https://arxiv.org/abs/1309.5056>
