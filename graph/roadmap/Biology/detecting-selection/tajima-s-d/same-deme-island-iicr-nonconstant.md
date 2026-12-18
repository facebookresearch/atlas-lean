# The same-deme inverse coalescence rate is not constant

In the symmetric island coalescent with an integer $n\ge 2$ of demes of constant haploid size $N\ge 2$, sample two distinct genomes without replacement from one deme at the present. Measure backward time $t$ in units of $N$ generations. Each lineage migrates at a total rate $M/2>0$ to a uniformly chosen different deme, and the pair coalesces at rate $1$ when in the same deme and at rate $0$ otherwise. Let $\lambda_s(t)$ be the inverse instantaneous coalescence rate of this pair, computed with the continuous version of its density on $[0,\infty)$, and let $\beta$ be the smaller root of $x^2-(1+n\gamma)x+\gamma=0$, where $\gamma=M/(n-1)$. Then

$$
\lambda_s(0)=1<\frac{1}{\beta}=\lim_{t\to\infty}\lambda_s(t).
$$

Thus the rate's inverse varies with time even though every deme has constant size.

## Depends on

- [Distribution of the pairwise coalescence time in the island model](../../coalescent-theory/structured-coalescent/island-coalescence-time-distribution.md)
- [Inverse instantaneous coalescence rate of a pairwise coalescence time](../../coalescent-theory/inverse-instantaneous-coalescence-rate/iicr-of-a-pairwise-coalescence-time.md)

## Proof depends on

- [Inverse coalescence rate for two genomes from one deme](same-deme-island-iicr-formula.md)

## Sources

- O. Mazet, W. Rodríguez, S. Grusea, S. Boitard and L. Chikhi, On the importance of being structured: instantaneous coalescence rates and human evolution—lessons for ancestral population size inference?, Heredity 116 (2016), 362–371, doi:10.1038/hdy.2015.104, section Linking population structure and population size change and Figure 1; November 9, 2015 preprint, doi:10.1101/031062, p. 11, equation (16) and the discussion following it, and p. 13, equation (17).
