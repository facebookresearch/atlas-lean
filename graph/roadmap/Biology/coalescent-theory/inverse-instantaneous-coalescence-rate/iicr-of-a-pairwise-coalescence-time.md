# Inverse instantaneous coalescence rate of a pairwise coalescence time

Let $F$ be a probability measure on $\mathbb R$ (in the coalescent model, the law of the pairwise
coalescence time $T_2 \ge 0$; no assumption $F((-\infty, 0)) = 0$ is needed) that is absolutely
continuous, with a measurable Lebesgue density $f$ taking values in $[0,\infty]$, survival function
$R(t)=F((t,\infty))$ and $t_*=\sup\{t\ge 0:R(t)>0\}$, possibly $+\infty$. Then
$F([t,\infty))=R(t)$ for every $t$, the [hazard measure](../../../Probability/nonparametric-survival/survival-regression-and-large-sample-theory/counting-processes-and-compensators/part-02/hazard-measure-with-density.md) of $F$ has Lebesgue density $h(t)=f(t)/R(t)$,
and for $t\ge 0$, $t\lt t_*$ if and only if $R(t)>0$. For $0\le t\lt t_*$, the **inverse instantaneous
coalescence rate** (IICR) equals the reciprocal of the hazard rate:

$$\mathrm{IICR}(t)=\frac{R(t)}{f(t)}=h(t)^{-1}.$$

For $t\ge 0$, the IICR is $+\infty$ when $f(t)=0$ and $R(t)>0$, and it is undefined exactly when
$R(t)=0$. Two measurable densities of $F$ give IICRs that agree Lebesgue-almost everywhere.

## Sources

- S. Boitard, A. Arredondo, L. Chikhi, and O. Mazet, "Heterogeneity in effective size across the genome: effects on the inverse instantaneous coalescence rate (IICR) and implications for demographic inference under linked selection", Genetics (2022), definition of the IICR and Equation 2, <https://doi.org/10.1093/genetics/iyac008> (PMC8893248).
- O. Mazet, W. Rodríguez, S. Grusea, S. Boitard, and L. Chikhi, "On the importance of being structured: instantaneous coalescence rates and human evolution--lessons for ancestral population size inference?", Heredity 116 (2016), 362–371, Equations 5 and 9, <https://doi.org/10.1038/hdy.2015.104>.
