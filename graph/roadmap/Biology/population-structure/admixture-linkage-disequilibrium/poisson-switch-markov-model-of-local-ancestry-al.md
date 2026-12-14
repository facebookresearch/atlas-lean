# Stationary Poisson-relabeling model of local ancestry

Fix a recombination-exposure parameter $T>0$ per Morgan and
$\alpha\in[0,1]$. On the whole real line take a stationary homogeneous
Poisson point process of intensity $T$. Label the intervals between
successive points independently Bernoulli$(\alpha)$, independently of
those points, and let $I_x$ be the label at position $x$ (using the interval
to the right at an endpoint). Label $1$ is ancestry $A$.
The Poisson points are **candidate relabeling points**, not necessarily
ancestry changes: adjacent labels can agree.

Equivalently, this is a stationary two-state Markov chain in the spatial
coordinate, with $0\to1$ rate $\alpha T$ and $1\to0$ rate $(1-\alpha)T$.
The stationary initial label is Bernoulli$(\alpha)$; at $\alpha=0$ or $1$
the ancestry process is constant almost surely.

## Depends on

- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Background

- [Discrete-generation pulse ancestry covariance](allele-cov-ancestry-pulse.md)

## Expansion

Prove the [Markov-chain rate equivalence](poisson-relabeling-two-state-markov-equivalence.md) and the [stationary mean and exponential covariance](poisson-relabeling-mean-and-exponential-covariance.md).

Distinguish this spatial idealization from the [discrete-generation pulse ancestry covariance](allele-cov-ancestry-pulse.md) $\alpha(1-\alpha)(1-r)^n$, which requires a recombination map and time convention to relate to the spatial exponential, and retain Gravel's somatic-sampling convention $T=t-1$ for a pulse $t$ generations ago.

## Sources

- S. Gravel, *Population genetics models of local ancestry*, Genetics 191 (2012), 607–619, <https://doi.org/10.1534/genetics.112.139808>, <https://arxiv.org/abs/1202.4811>, Model 2, Figure 3(a), and the discussion preceding equation (1), pp. 10–11 of arXiv v2. The labeling construction and covariance calculation are explicit above.
