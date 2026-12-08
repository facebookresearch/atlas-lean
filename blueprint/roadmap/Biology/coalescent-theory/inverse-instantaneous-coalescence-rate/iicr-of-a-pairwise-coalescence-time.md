# Inverse instantaneous coalescence rate of a pairwise coalescence time

Let $T_2$ be a
nonnegative, almost surely finite coalescence time for a sample of two genes, with an absolutely
continuous law, density $f$ and survival function $R(t)=\Pr(T_2>t)$. Let
$t_*=\sup\{t\ge 0:R(t)>0\}$. On $0\le t\lt t_*$, the **inverse instantaneous coalescence rate** (IICR)
is the reciprocal of the hazard rate $h(t)=f(t)/R(t)$:

$$\mathrm{IICR}(t)=\frac{R(t)}{f(t)}.$$

The ratio is $+\infty$ when $f(t)=0$ and $R(t)>0$; it is not defined where $R(t)=0$. As a functional
of the law it is defined up to almost-everywhere equality, since a density can be changed on a null
set. For example, for $T_2=1+\mathrm{Exp}(1)$ the usual density gives an infinite IICR on $[0,1)$.

## Sources

- S. Boitard, A. Arredondo, L. Chikhi, and O. Mazet, "Heterogeneity in effective size across the genome: effects on the inverse instantaneous coalescence rate (IICR) and implications for demographic inference under linked selection", Genetics (2022), definition of the IICR and Equation 2, <https://doi.org/10.1093/genetics/iyac008> (PMC8893248).
- O. Mazet, W. Rodríguez, S. Grusea, S. Boitard, and L. Chikhi, "On the importance of being structured: instantaneous coalescence rates and human evolution--lessons for ancestral population size inference?", Heredity 116 (2016), 362–371, Equations 5 and 9, <https://doi.org/10.1038/hdy.2015.104>.
