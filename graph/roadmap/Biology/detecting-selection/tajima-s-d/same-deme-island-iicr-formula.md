# Inverse coalescence rate for two genomes from one deme

Consider the symmetric island coalescent with an integer $n\ge 2$ of demes, each of constant size $N\ge 2$ haploid genomes. Measure time $t\ge 0$ backward from the present in units of $N$ generations. Each lineage migrates at total rate $M/2$, where $M>0$, with its destination uniform among the other demes. Two lineages coalesce at rate $1$ while in the same deme and cannot coalesce while in different demes. Let $T_2$ be the coalescence time of two distinct genomes sampled without replacement from the same deme at $t=0$, and let $f_s$ be its continuous density. Set $\gamma=M/(n-1)$ and let $\alpha>\beta$ be the roots of $x^2-(1+n\gamma)x+\gamma=0$. For every $t\ge 0$, the inverse instantaneous coalescence rate is

$$
\lambda_s(t)=\frac{\Pr(T_2>t)}{f_s(t)}=\frac{(1-\beta)e^{-\alpha t}+(\alpha-1)e^{-\beta t}}{(\alpha-\gamma)e^{-\alpha t}+(\gamma-\beta)e^{-\beta t}}.
$$

## Depends on

- [Distribution of the pairwise coalescence time in the island model](../../coalescent-theory/structured-coalescent/island-coalescence-time-distribution.md)
- [Inverse instantaneous coalescence rate of a pairwise coalescence time](../../coalescent-theory/inverse-instantaneous-coalescence-rate/iicr-of-a-pairwise-coalescence-time.md)

## Proof depends on

None.

## Sources

- O. Mazet, W. Rodríguez, S. Grusea, S. Boitard and L. Chikhi, On the importance of being structured: instantaneous coalescence rates and human evolution—lessons for ancestral population size inference?, Heredity 116 (2016), 362–371, doi:10.1038/hdy.2015.104, section Linking population structure and population size change; November 9, 2015 preprint, doi:10.1101/031062, p. 11, equation (16).
