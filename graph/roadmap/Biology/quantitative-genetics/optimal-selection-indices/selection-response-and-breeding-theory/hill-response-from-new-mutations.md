# Hill's asymptotic response from new mutations

Under sustained directional selection on genes of small effect, new mutations produce an asymptotic response per generation equal, to leading order, to twice the effective size times the mutational variance times the selection intensity over the phenotypic standard deviation.

Let a diploid population of effective size $N_e$ undergo truncation selection of intensity $i>0$ on an additive trait with phenotypic standard deviation $\sigma_P>0$, let new mutations arise each generation contributing mutational variance $\sigma_m^2$, and assume each mutant effect $a$ satisfies $N_e|a|i/\sigma_P\ll1$ so fixation probabilities are linear in the selection coefficient.

**Theorem (Hill, 1982).** Under the hypotheses above the asymptotic response per generation satisfies

$$
r_\infty=2N_e\,\sigma_m^2\,\frac{i}{\sigma_P}\,\bigl(1+o(1)\bigr)\qquad\text{as}\ \max N_e|a|\,i/\sigma_P\to0,
$$

and it is approached on a timescale of order $2N_e$ generations, the time needed for mutations arising after the start of selection to fix.

## Depends on

None.

## Proof depends on

- [Breeder's equation](../../breeder-s-equation/response-eq.md)
- [Neutral drift of the mean of an additive trait under the infinitesimal model](../../mendelian-segregation-and-the-infinitesimal-mode/neutral-drift-of-a-quantitative-trait-mean.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Selection coefficient of a new allele of effect a under truncation.
2. Fixation probability of new mutations of small effect.
3. Summation over mutations giving the asymptotic rate.

## Sources

- [W. G. Hill, *Rates of change in quantitative traits from fixation of new mutations*, Proceedings of the National Academy of Sciences USA 79 (1982), 142-145](https://doi.org/10.1073/pnas.79.1.142)
