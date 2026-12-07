# Binomial thinning of a Poisson count

This page asks what law a Poisson count has after binomial thinning, where each unit of the count is kept independently with one fixed probability. This is the basic step used to add known signal to RNA-seq counts.

Let $y$ be a count with mean $a \ge 0$. Let $b \in [0,1]$ be a retention probability. Let $\tilde y$ be the count obtained from $y$ by drawing $\tilde y \mid y \sim \mathrm{Binomial}(y, b)$, that is, by keeping each of the $y$ units independently with probability $b$.

**Lemma (Poisson thinning).** If $y \sim \mathrm{Poisson}(a)$ and $\tilde y \mid y \sim \mathrm{Binomial}(y, b)$ with $b \in [0,1]$, then $\tilde y \sim \mathrm{Poisson}(ab)$.

## Depends on

None.

## Proof depends on

- [Thinning of a Poisson process](../../../../../Probability/point-processes/poisson-processes/thinning.md)

## Sources

- D. Gerard, "Data-based RNA-seq simulations by binomial thinning", BMC Bioinformatics 21 (2020), Lemma 1, <https://doi.org/10.1186/s12859-020-3450-9>, PMCID: PMC7245910.
