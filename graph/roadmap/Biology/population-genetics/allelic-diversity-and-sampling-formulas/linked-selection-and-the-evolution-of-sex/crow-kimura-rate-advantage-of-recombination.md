# Crow–Kimura rate advantage of recombination

Crow and Kimura compared how fast beneficial mutations at different loci are incorporated with and without recombination, in an approximation in which an asexual population can only carry mutations that arise in the single lineage destined to fix; the sexual advantage grows with $NU\log N$.

Let beneficial mutations at many loci arise at total rate $U$ per individual per generation in a population of size $N$, each with selective advantage $s > 0$ and establishment probability approximately $2s$; in the sexual population recombination is free, and in the asexual population adopt the Crow–Kimura approximation that a mutation can be incorporated only if it arises in the lineage that is currently sweeping, each sweep lasting about $\log(2N)/s$ generations.

**Theorem (Crow and Kimura, 1965).** Under the hypotheses above, the sexual population incorporates beneficial mutations at rate approximately $2NUs$ per generation, while in the stated approximation the asexual rate is limited to about one sweep per sweep duration, so the ratio of rates is approximately

$$
\frac{\text{rate (sexual)}}{\text{rate (asexual)}} \approx \max\big\{1,\ 2NU\log(2N)\big\}.
$$

The comparison is an approximation: an asexual lineage can carry several beneficial mutations that arose on it, and later clonal-interference theory refines the asexual rate. The advantage of recombination is negligible when $NU\log N \ll 1$.

## Depends on

- [Haldane's survival probability of a mutant](../../haldane-s-survival-probability-of-a-beneficial-m/survival-prob.md)

## Proof depends on

- [Haldane's survival probability of a mutant](../../haldane-s-survival-probability-of-a-beneficial-m/survival-prob.md)
- [Clonal interference](../../selection-migration-and-transmission/interference-between-linked-selected-loci/clonal-interference.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Establishment probability of a beneficial mutation and the sweep duration.
2. Incorporation rate with free recombination.
3. Asexual rate in the one-sweeping-lineage approximation and the ratio of rates.

## Sources

- [J. F. Crow and M. Kimura, *Evolution in sexual and asexual populations*, Amer. Natur. 99 (1965), 439–450](https://doi.org/10.1086/282389)
