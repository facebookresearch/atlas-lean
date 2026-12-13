# Lynch-Hill mutation-drift equilibrium of additive variance

For a neutral additive trait, drift erodes additive variance at rate $1/(2N_e)$ per generation while mutation adds $V_m$, so the expected additive variance converges to $2N_eV_m$.

Let a diploid population of effective size $N_e\ge1$ carry a neutral additive trait with no selection, let each generation add mutational variance $V_m\ge0$, and let $V_A(t)$ be the expected within-population additive variance.

**Theorem (Lynch and Hill, 1986).** Under the hypotheses above

$$
V_A(t+1)=\Bigl(1-\frac{1}{2N_e}\Bigr)V_A(t)+V_m,\qquad \lim_{t\to\infty}V_A(t)=2N_eV_m,
$$

and the approach to equilibrium is geometric with ratio $1-1/(2N_e)$.

## Depends on

None.

## Proof depends on

- [Neutral drift of the mean of an additive trait under the infinitesimal model](../../mendelian-segregation-and-the-infinitesimal-mode/neutral-drift-of-a-quantitative-trait-mean.md)
- [The infinitesimal model of inheritance](../../mendelian-segregation-and-the-infinitesimal-mode/infinitesimal-model-definition.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Neutral additive model with mutation and drift.
2. Recursion for expected within-population additive variance.
3. Equilibrium 2 N_e V_m and convergence rate.

## Sources

- [M. Lynch and W. G. Hill, *Phenotypic evolution by neutral mutation*, Evolution 40 (1986), 915-935](https://doi.org/10.1111/j.1558-5646.1986.tb00561.x)
