# Inverse instantaneous coalescence rate of a pairwise coalescence time

Let $T_2$ be a nonnegative, almost surely finite coalescence time for a sample of two genes, with an absolutely continuous law, density $f$ and survival function $R(t)=\Pr(T_2>t)$. Let $t_*=\sup\{t\ge 0:R(t)>0\}$. On $0\le t<t_*$, the **inverse instantaneous coalescence rate** (IICR) is the reciprocal of the [hazard rate](../../../../Probability/nonparametric-survival/survival-regression-and-large-sample-theory/counting-processes-and-compensators/part-02/hazard-measure-with-density.md) $h(t)=f(t)/R(t)$:

$$\mathrm{IICR}(t)=\frac{R(t)}{f(t)}.$$

The ratio is $+\infty$ when $f(t)=0$ and $R(t)>0$; it is not defined where $R(t)=0$. As a functional of the law it is defined up to almost-everywhere equality, since a density can be changed on a null set. For example, for $T_2=1+\mathrm{Exp}(1)$ the usual density gives an infinite IICR on $[0,1)$.

## Expansion

For reconstruction on intervals with positive survival, see the [survival function of a lifetime with a given hazard rate](../../../../Probability/nonparametric-survival/reliability-and-monitoring/measure-real-lt-eq-exp-of-hazard.md). For the population-size interpretation in a single panmictic population, see [the pairwise coalescence time under a variable population size](../../site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/pair-coalescence-time-under-variable-size.md). The definition refers to the law of a waiting time, not to a directly observed population size.

Statement prerequisites:

- [Hazard rate of a measure with a density](../../../../Probability/nonparametric-survival/survival-regression-and-large-sample-theory/counting-processes-and-compensators/part-02/hazard-measure-with-density.md)

Proof prerequisites:

None; this page defines the reciprocal hazard. The survival theorem below is a related result, not a prerequisite for the definition.

## Sources

- S. Boitard, A. Arredondo, L. Chikhi, and O. Mazet, "Heterogeneity in effective size across the genome: effects on the inverse instantaneous coalescence rate (IICR) and implications for demographic inference under linked selection", Genetics (2022), definition of the IICR and Equation 2, <https://doi.org/10.1093/genetics/iyac008> (PMC8893248).
- O. Mazet, W. Rodríguez, S. Grusea, S. Boitard, and L. Chikhi, "On the importance of being structured: instantaneous coalescence rates and human evolution--lessons for ancestral population size inference?", Heredity 116 (2016), 362–371, Equations 5 and 9, <https://doi.org/10.1038/hdy.2015.104>.
