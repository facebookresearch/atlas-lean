# Bachtrog–Gordo rate of adaptive evolution of asexual populations under Muller's ratchet

On a non-recombining chromosome, beneficial mutations establish mainly in backgrounds near the least-loaded class, so background selection and clicks of Muller's ratchet reduce the rate of adaptive substitution; Bachtrog and Gordo quantified this reduction.

Let a non-recombining chromosome in a population of size $N$ receive deleterious mutations at rate $U > 0$ with multiplicative effect $s_d \in (0,1)$ and beneficial mutations at rate $U_b > 0$ with effect $s_b > 0$, with $s_b < s_d$ so that only mutation-free backgrounds support establishment to first order, beneficial mutations rare enough not to interfere with one another, and the least-loaded class of reference size $n_0 = Ne^{-U/s_d} \ge 1$.

**Theorem (Bachtrog and Gordo, 2004).** Under the hypotheses above, to first order in the selection coefficients the rate of adaptive substitution satisfies

$$
k_b \lesssim 2NU_b\,s_b\,e^{-U/s_d} < 2NU_b\,s_b,
$$

the right side being the rate with free recombination; clicks of the ratchet during the establishment of a beneficial mutation reduce $k_b$ further, as quantified numerically by the authors, so adaptation is strongly impeded when $U/s_d$ is large.

## Depends on

- [Poisson equilibrium of multiplicative mutation–selection balance in an asexual population](../../mutation-selection-balance/poisson-equilibrium-of-asexual-mutation-selection-balance.md)
- [Almost-sure repeated clicking of a finite mutation ratchet](../../mutation-selection-balance/muller-s-ratchet-model-and-almost-sure-clicking.md)

## Proof depends on

- [Poisson equilibrium of multiplicative mutation–selection balance in an asexual population](../../mutation-selection-balance/poisson-equilibrium-of-asexual-mutation-selection-balance.md)
- [Almost-sure repeated clicking of a finite mutation ratchet](../../mutation-selection-balance/muller-s-ratchet-model-and-almost-sure-clicking.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Poisson background on a non-recombining chromosome and the least-loaded class.
2. Establishment of beneficial mutations on mutation-free backgrounds.
3. Effect of ratchet clicks on adaptive substitution (numerical results).

## Sources

- [D. Bachtrog and I. Gordo, *Adaptive evolution of asexual populations under Muller's ratchet*, Evolution 58 (2004), 1403–1413](https://doi.org/10.1111/j.0014-3820.2004.tb01722.x)
