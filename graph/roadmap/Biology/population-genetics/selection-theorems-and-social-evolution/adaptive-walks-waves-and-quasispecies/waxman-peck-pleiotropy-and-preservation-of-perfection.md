# Waxman–Peck pleiotropy and the preservation of perfection

In a continuum-of-alleles model of mutation and stabilizing selection in which each mutation affects many traits, Waxman and Peck showed that for high pleiotropy the stationary distribution of allelic effects contains a point mass at the optimum, so a positive fraction of the population is exactly optimal.

Let alleles be described by effects $x \in \mathbb{R}^n$ on $n$ traits, let fitness be $w(x) = \exp(-\|x\|^2/(2V_s))$ (Gaussian stabilizing selection), let mutation occur at rate $u$ per generation with the new allelic effect obtained by adding an independent Gaussian displacement, and let the population be haploid and infinite, at a stationary distribution.

**Theorem (Waxman and Peck, 1998).** Under the hypotheses above, the stationary distribution is unique, and for $n$ above a threshold (with $n > 3$ in the regime of small mutation rate studied) it has the form

$$
\pi(dx) = c\,\delta_0(dx) + (1 - c)\,\rho(x)\,dx, \qquad 0 < c < 1,
$$

with $\rho$ a density, whereas for small $n$ the stationary distribution is absolutely continuous ($c = 0$); the singular component arises because, in high dimension, most mutations from the optimum are so deleterious that the optimal allele is maintained by selection against them.

## Depends on

- [Law of a mutational increment](../../../quantitative-genetics/continuum-of-alleles-model-of-mutation-and-stabi/mutation-law.md)

## Proof depends on

- [Law of a mutational increment](../../../quantitative-genetics/continuum-of-alleles-model-of-mutation-and-stabi/mutation-law.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Continuum-of-alleles model with n-dimensional effects.
2. Stationary integral equation.
3. Emergence of a singular component for high pleiotropy.

## Sources

- [D. Waxman and J. R. Peck, *Pleiotropy and the preservation of perfection*, Science 279 (1998), 1210–1213](https://doi.org/10.1126/science.279.5354.1210)
