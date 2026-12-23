# Neutral heterozygosity retained after a hard sweep

Let $N>1$ be an integer. In a population of $2N$ chromosomes, let the frequency of the favored allele $B$ follow the [logistic trajectory](../sweep-traj.md) with selection coefficient $s>0$ from $1/(2N)$ at time $0$ to $1-1/(2N)$ at the [end of the sweep](../sweep-duration.md), time $T$. Consider a linked neutral locus with recombination probability $r$ per generation.

Sample two distinct chromosomes at random from those carrying $B$ at time $T$. Write $p_{22}$ for the probability that their neutral lineages have distinct ancestors at time $0$.

In the hitchhiking model each neutral copy inherits the allele of its ancestor at time $0$. For two distinct ancestors the probability of different alleles is the pre-sweep heterozygosity $H_0$. Let $H_\infty$ be the probability of different neutral alleles in the sample at time $T$. If $H_0>0$, the fraction of heterozygosity retained is

$$\frac{H_\infty}{H_0}=p_{22}.$$

## Depends on

- [Logistic trajectory of a selective sweep](../sweep-traj.md)
- [Ancestral count probabilities for a sample taken at the end of a sweep](escape-from-a-sweep-by-recombination.md)
- [Duration of a logistic sweep between two frequencies](../sweep-duration.md)

## Sources

- R. Durrett, [*Probability Models for DNA Sequence Evolution*](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf), 2nd ed., Springer (2008), author's final version, §6.5, pp. 226–229 (neutral locus and logistic model), p. 231 (initial frequency) and p. 233, equation (6.42) and the definition of $p_{22}$ immediately below it. Here $T$ denotes the book's $2\tau$.
