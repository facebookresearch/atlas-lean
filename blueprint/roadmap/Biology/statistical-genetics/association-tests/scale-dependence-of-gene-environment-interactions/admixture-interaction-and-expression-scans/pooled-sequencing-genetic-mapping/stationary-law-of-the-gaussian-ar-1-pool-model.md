# Stationary law of the Gaussian AR(1) pool model

This page replaces the binomial switch counts of the pool count chain by normal laws. This gives a continuous model of the fraction of a sequenced pool that carries the first parent's allele along a chromosome. The page asks what kind of process this model is and what its stationary law is.

A pool of $N$ haploid segregants from a cross between two parental strains is sequenced. Divide a chromosome into blocks $i = 1, \dots, L$ small enough that the probability $r \in (0, \tfrac12)$ of an odd number of crossovers between adjacent blocks in one individual is effectively the probability of one crossover, assume no crossover interference, and let $x_i$ be the fraction of the pool carrying the first parent's allele in block $i$. Away from any locus affecting the selected phenotype, the counts follow the discrete chain $N x_{i+1} = N x_i - k + j$ with independent $k \sim \mathrm{Bin}(N x_i, r)$ and $j \sim \mathrm{Bin}(N(1 - x_i), r)$. Here $k$ counts the individuals that switch from the first parent's allele to the second between blocks $i$ and $i+1$, $j$ counts those that switch the other way, and $\mathrm{Bin}(n, q)$ is the binomial law of the number of successes in $n$ independent trials with success probability $q$. $\mathcal N(m, s^2)$ is the normal law with mean $m$ and variance $s^2$, and $w_i$ is the noise added at the step from block $i$ to block $i+1$. A first-order autoregressive process is one in which each value is a fixed linear function of the previous value plus independent noise.

**Theorem.** Approximating both binomials by normals,
$$x_{i+1} = (1 - 2r)\,x_i + r + w_i, \qquad w_i \sim \mathcal N\!\Big(0, \frac{r(1-r)}{N}\Big),$$
a first-order autoregressive process whose stationary law is $\mathcal N\big(\tfrac12, \tfrac1{4N}\big)$, matching the mean and variance of $\mathrm{Bin}(N,\tfrac12)/N$.

## Depends on

- [Binomial probability mass function](../../../../../cancer-genomics/detection-power-for-somatic-mutations/binom-pmf.md): the switch counts and the stationary law
- [Pool count chain: Bin(N, 1/2) stationary, reversible](pool-count-chain-bin-n-1-2-stationary-reversible.md)

## Proof depends on

- [Variance of an AR(1) step with equal input and output variances](../../../../../../Probability/point-processes/stationary-ar-1-variance/stationary-ar1-variance.md): the stationary variance $1/(4N)$

## Expansion

In the Gaussian version the stationary variance $V$ solves $V = (1-2r)^2 V + r(1-r)/N$, so $V = r(1-r)/(N(1 - (1-2r)^2)) = 1/(4N)$.

## Sources

- M. D. Edwards, D. K. Gifford, "High-resolution genetic mapping with pooled sequencing", BMC Bioinformatics 13 (Suppl. 6) (2012), S8, <https://doi.org/10.1186/1471-2105-13-s6-s8> (PMC3358661), Methods, "Transition probabilities".
