# Coop–Ralph theory of neutral diversity under general selective sweeps

Recurrent selective sweeps lower neutral diversity at linked sites. Treating each sweep as an instantaneous event that makes two linked lineages coalesce with a sweep-type-dependent probability, expected pairwise diversity is $\theta/(1+2NJ)$, where $J$ integrates the sweep rate against that coalescence probability.

Let a diploid population of constant effective size $N$ have neutral mutation rate $\mu$ per site, $\theta = 4N\mu$, and let beneficial substitutions occur along the chromosome as a Poisson process of rate $\nu > 0$ per base pair per generation. For a neutral site at recombination distance $r \ge 0$ from a sweep, let $P_c(r) \in [0,1]$ be the probability that two lineages sampled after the sweep are forced to coalesce during it; for a hard sweep with selection coefficient $s > 0$ and $2Ns \gg 1$, $P_c(r) \approx \exp(-2r\log(2Ns)/s)$. Set $J = \int \nu P_c(r(x))\,dx$ over the map, assumed finite.

**Theorem (Coop and Ralph, 2012).** Under the hypotheses above, with sweeps rare enough not to overlap and coalescence by drift occurring at rate $1/(2N)$ per generation, the pairwise coalescence time is exponential with total rate $1/(2N) + J$ to leading order, so the expected pairwise diversity at the focal neutral site is

$$
\mathbb{E}[\pi] = \frac{\theta}{1 + 2NJ}.
$$

Soft sweeps from standing variation or recurrent mutation and partial sweeps enter only through smaller values of $P_c(r)$, which the theory computes for each sweep type; without sweeps ($\nu = 0$) the neutral value $\theta$ is recovered.

## Depends on

- [Reduction of neutral heterozygosity by a selective sweep](../../../detecting-selection/selective-sweeps/hitchhiking-approximation.md)
- [Genealogies of soft sweeps](../../../detecting-selection/selective-sweeps/genealogies-under-selection/soft-sweeps-and-standing-variation.md)

## Proof depends on

- [Reduction of neutral heterozygosity by a selective sweep](../../../detecting-selection/selective-sweeps/hitchhiking-approximation.md)
- [Genealogies of soft sweeps](../../../detecting-selection/selective-sweeps/genealogies-under-selection/soft-sweeps-and-standing-variation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Coalescent with instantaneous sweep events as a Poisson process along the map.
2. Pairwise coalescence probability during one hard, soft or partial sweep.
3. Expected diversity and site frequency spectrum under recurrent sweeps.

## Sources

- [G. Coop and P. Ralph, *Patterns of neutral diversity under general models of selective sweeps*, Genetics 192 (2012), 205–224](https://doi.org/10.1534/genetics.112.141861)
