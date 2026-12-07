# Pool count chain: Bin(N, 1/2) stationary, reversible

This page follows, from one chromosome block to the next, the number of segregants in a sequenced pool that carry the first parent's allele, away from any locus affecting the selected phenotype. It asks which law of this count is stationary and whether its chain is reversible.

A pool of $N$ haploid segregants from a cross between two parental strains is sequenced. Divide a chromosome into blocks $i = 1, \dots, L$ small enough that the probability $r \in (0, \tfrac12)$ of an odd number of crossovers between adjacent blocks in one individual is effectively the probability of one crossover, assume no crossover interference, and let $x_i$ be the fraction of the pool carrying the first parent's allele in block $i$, so that $N x_i$ is the number of such individuals. The chain is the Markov chain of the counts $N x_1, N x_2, \dots, N x_L$ along the blocks, with states $0, 1, \dots, N$. Away from any locus affecting the selected phenotype, each individual carries either parental allele with probability $\tfrac12$. Let $k$ be the number of the $N x_i$ carriers of the first parent's allele in block $i$ that switch to the second parent's allele in block $i+1$, and let $j$ be the number of the other $N(1 - x_i)$ individuals that switch to the first parent's allele in block $i+1$. $\mathrm{Bin}(n, q)$ is the binomial law of the number of successes in $n$ independent trials, each with success probability $q$. A law is stationary when, if $N x_i$ has that law, $N x_{i+1}$ has it too; the chain is reversible when, started from its stationary law, the probability of a step from count $a$ to count $b$ equals that of a step from $b$ to $a$ (detailed balance).

**Theorem.** $N x_{i+1} = N x_i - k + j$ with independent $k \sim \mathrm{Bin}(N x_i, r)$ and $j \sim \mathrm{Bin}(N(1 - x_i), r)$. The law $N x_i \sim \mathrm{Bin}(N, \tfrac12)$ is stationary, and the chain is reversible.

## Depends on

- [Binomial probability mass function](../../../../../cancer-genomics/detection-power-for-somatic-mutations/binom-pmf.md): the switch counts and the stationary law
- [Stationary distribution](../../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Reversible stochastic matrix](../../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/is-reversible.md)

## Proof depends on

- [Detailed balance implies stationarity](../../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/detailed-balance-is-stationary.md): stationarity of $\mathrm{Bin}(N, \tfrac12)$

## Expansion

Each of the $N x_i$ carriers of the first allele switches parental origin across the boundary with probability $r$, and likewise for the others, which gives the discrete transition. If the individuals' origins in block $i$ are independent fair coins, each still is after an independent flip with probability $r$, so $\mathrm{Bin}(N,\tfrac12)$ is stationary; each individual's origin is a reversible two-state chain, and so is the count.

## Sources

- M. D. Edwards, D. K. Gifford, "High-resolution genetic mapping with pooled sequencing", BMC Bioinformatics 13 (Suppl. 6) (2012), S8, <https://doi.org/10.1186/1471-2105-13-s6-s8> (PMC3358661), Methods, "Transition probabilities", "Initial probabilities" and "Inference: discrete model".
