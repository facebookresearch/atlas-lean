# PSMC transition density conditional on recombination

Let $s>0$ be the current pairwise coalescence time, in units of $2N_0$
generations for reference size $N_0>0$. Let $\lambda$ be the relative
effective population size, positive and constant on each of finitely many
time intervals partitioning $[0,\infty)$, including a final unbounded
interval. In the pairwise sequentially Markovian coalescent (PSMC), the
density in the new time $t>0$ conditional on a recombination is

$$
q(t\mid s)=\frac{1}{s\lambda(t)}
\int_0^{\min\{s,t\}}
\exp\left(-\int_u^t\frac{dv}{\lambda(v)}\right)\,du.
$$

This is the recombination component only. It does not include the
probability of retaining the old time in the absence of recombination.

## Depends on

- [Time grid and hidden states of PSMC](time-grid.md)

## Proof depends on

None.

## Related topics

- [Pairwise sequentially Markov coalescents SMC and SMC′](../../../../../Biology/coalescent-theory/two-locus-coalescent/sequentially-markov-coalescent-smc-smc-pairwise.md) treats the constant-size case and distinguishes the two reattachment rules.

## Sources

- H. Li and R. Durbin, [*Inference of Human Population History From Whole Genome Sequence of A Single Individual*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/), PMC author manuscript, Online Methods, [PSMC overview](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/#S7), second display and following paragraph (conditional density and piecewise-constant size), and [time scaling](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/#S8) (units); published version: *Nature* 475 (2011), 493–496 (not read; unverified).
