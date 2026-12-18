# Stam's distribution of the fraction of the genome identical by descent in finite random-mating populations

In a finite random-mating population founded by unrelated genomes, the expected number of junctions on a chromosome of map length $L$ after $t$ generations is $2NL(1-(1-1/(2N))^t)$, determining the distribution of genome-wide identity by descent.

Consider a diploid random-mating population of constant size $N$ founded at generation $0$ by $2N$ distinct genomes, with crossovers forming a Poisson process of rate $1$ per Morgan per meiosis. On a chromosome of map length $L$ Morgans, a junction is a point where the founder origin of the chromosome changes.

**Theorem (Stam, 1980).** The expected number of junctions on a chromosome at generation $t$ is

$$
\mathbb E[J_t] = 2NL\Bigl(1 - \bigl(1 - \tfrac{1}{2N}\bigr)^{t}\Bigr),
$$

and the fraction of the genome of an individual that is identical by descent has mean $F_t = 1 - (1 - 1/(2N))^t$ and an explicit variance that decreases with $L$ and depends on the junction process; this extends Fisher's theory of junctions to finite populations.

## Depends on

- [Identity by descent under a Wright–Fisher genealogy](../../../population-genetics/effective-population-size/identical-by-descent.md)
- [Count-sampled and position-sampled ancestry tract lengths](../../admixture-linkage-disequilibrium/tract-length-law-in-the-poisson-switch-model.md)

## Proof depends on

- [Geometric decay of heterozygosity under Wright–Fisher drift](../../../population-genetics/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)
- [Thinning of a Poisson process](../../../../Probability/point-processes/poisson-processes/thinning.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fisher's junctions created by crossovers between segments of different founder origin.
2. Recursion for the expected number of junctions, using the probability that the two parental segments at a crossover differ in origin.
3. Mean and variance of the identity-by-descent fraction and their dependence on map length and time.

## Sources

- [Stam, *The distribution of the fraction of the genome identical by descent in finite random mating populations*, Genetical Research (1980)](https://doi.org/10.1017/S0016672300014002)
