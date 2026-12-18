# Haigh's least-loaded class of Muller's ratchet

In an asexual population with multiplicative deleterious mutations, the deterministic mutation–selection equilibrium is Poisson with mean $U/s$, so the mutation-free class has reference size $n_0 = Ne^{-U/s}$; Haigh identified $n_0$ as the main quantity governing how fast Muller's ratchet clicks.

Let an asexual haploid population of constant size $N$ evolve in discrete generations as in the finite ratchet model: an individual with $k$ mutations has relative fitness $(1-s)^k$ with $0 < s < 1$, each offspring acquires an independent Poisson number of new mutations with mean $U > 0$, and there is no back mutation or recombination. Write $k_{\min}(t)$ for the smallest load present at time $t$; a click is an increase of $k_{\min}$.

**Theorem (Haigh, 1978).** Under the hypotheses above, in the infinite-population recursion with the same fitness and mutation rules the load distribution measured from the least-loaded class converges to the Poisson law with mean $U/s$, so the deterministic reference size of the least-loaded class in a population of $N$ is

$$
n_0 = N\,e^{-U/s}.
$$

In the finite population this is a reference value, not the size just after a click (for $N = 1$ the new least-loaded class always has exactly one member). Haigh's approximate analysis of the best class, supported by simulation, shows that the click rate depends on the parameters chiefly through $n_0$ and $s$: clicks are frequent when $n_0$ is of order one or smaller and become very rare when $n_0 s$ is large.

## Depends on

- [Poisson equilibrium of multiplicative mutation–selection balance in an asexual population](../../mutation-selection-balance/poisson-equilibrium-of-asexual-mutation-selection-balance.md)
- [Almost-sure repeated clicking of a finite mutation ratchet](../../mutation-selection-balance/muller-s-ratchet-model-and-almost-sure-clicking.md)

## Proof depends on

- [Poisson equilibrium of multiplicative mutation–selection balance in an asexual population](../../mutation-selection-balance/poisson-equilibrium-of-asexual-mutation-selection-balance.md)
- [Almost-sure repeated clicking of a finite mutation ratchet](../../mutation-selection-balance/muller-s-ratchet-model-and-almost-sure-clicking.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Finite ratchet model and definition of clicks of the least-loaded class.
2. Convergence of the deterministic load distribution to the Poisson law with mean $U/s$.
3. Haigh's approximation of the best class and the regimes of slow and fast clicking in $n_0$ and $s$.

## Sources

- [J. Haigh, *The accumulation of deleterious genes in a population—Muller's Ratchet*, Theor. Popul. Biol. 14 (1978), 251–267](https://doi.org/10.1016/0040-5809%2878%2990027-8)
