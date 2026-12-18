# Nicholson et al.'s Gaussian drift model for differentiation from SNP data

Allele frequencies drifted from a common ancestral frequency $\pi$ have mean $\pi$ and variance $c_j\pi(1-\pi)$, and the population-specific drift parameters $c_j$ are identifiable from data on two or more populations.

Let $J \ge 2$ populations descend from a common ancestral population and drift independently, population $j$ for $t_j$ generations at diploid size $N_j$, without mutation or migration. At a biallelic locus with ancestral frequency $\pi$, drawn independently across loci from a non-degenerate distribution on $(0,1)$, let $x_j$ be the frequency in population $j$.

**Theorem (Nicholson, Smith, Jónsson, Gústafsson, Stefánsson and Donnelly, 2002).** Conditionally on $\pi$, the $x_j$ are independent with $\mathbb E[x_j \mid \pi] = \pi$ and $\operatorname{Var}(x_j \mid \pi) = c_j\pi(1-\pi)$, where $c_j = 1 - (1 - 1/(2N_j))^{t_j}$. Hence, for $j \ne k$,

$$
c_j = \frac{\operatorname{Var}(x_j) - \operatorname{Cov}(x_j, x_k)}{\mathbb E[x_j] - \mathbb E[x_jx_k]},
$$

so each $c_j$ is identifiable. The source models $x_j$ as Gaussian with these moments, truncated with atoms at $0$ and $1$, derives the likelihood for binomial samples, and interprets $c_j \approx t_j/(2N_j)$ as a population-specific measure of isolation.

## Depends on

- [Fixation index of equally weighted subpopulations](../../wright-s-f-statistics/fst.md)
- [Geometric decay of heterozygosity under Wright–Fisher drift](../../../population-genetics/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)

## Proof depends on

- [Lindeberg–Feller central limit theorem](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Pure-drift moments of descendant frequencies given the ancestral frequency.
2. Identification of $c_j$ from first and second moments across loci and populations.
3. Truncated Gaussian approximation and the likelihood for SNP samples.

## Sources

- [Nicholson, Smith, Jónsson, Gústafsson, Stefánsson and Donnelly, *Assessing Population Differentiation and Isolation from Single-Nucleotide Polymorphism Data*, Journal of the Royal Statistical Society Series B: Statistical Methodology (2002)](https://doi.org/10.1111/1467-9868.00357)
