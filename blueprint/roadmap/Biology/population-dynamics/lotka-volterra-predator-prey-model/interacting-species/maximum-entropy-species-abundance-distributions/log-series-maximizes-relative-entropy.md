# Fisher's log-series maximum relative entropy distribution

For every
fixed mean abundance `mean > 1`, there is a unique `ω ∈ (0, 1)` satisfying
`mean = -ω / ((1 - ω) * log (1 - ω))`, with `ω = exp (-λ₁)` for a positive
Lagrange multiplier `λ₁`. The distribution
`P(k + 1) = φ * ω^(k + 1) / (k + 1)`, `φ = -1 / log (1 - ω)`, is normalized
and has that mean. For every positive scale `c` of the improper Jeffreys
reference `c / (k + 1)`, it uniquely maximizes relative entropy among all
nonnegative normalized abundance distributions with this mean.
Finite mean also ensures absolute summability of the relative entropy series;
this is asserted as a conclusion rather than imposed on competitors.

The source writes Eq. (14) as `P(n) = φ e^(-ωn) / n`, with the multipliers of Eq. (13) in
`exp (∑ λⱼ hⱼ - 1)`: the `ω` here is its `e^(-ω)`, `λ₁` here is its `ω`, and the mean equation
rewrites its parameter equations after Eq. (14).

This is the countably infinite, weighted counterpart of
`Chemistry.FiniteEnsembles.shannonEntropy_le_shannonEntropy_boltzmannProb`.

The source does not prove that `ω` is unique, that the log-series is the global and only
maximizer, or that the relative entropy series converges absolutely for every abundance
distribution with finite mean.

## Sources

- S. Pueyo, F. He and T. Zillio, "The maximum entropy formalism and the idiosyncratic theory of biodiversity", Ecology Letters 10(11) (2007), 1017–1028, Eqs. (7) and (10)–(14) and the parameter equations after Eq. (14), https://doi.org/10.1111/j.1461-0248.2007.01096.x; the parametrization is due to R. A. Fisher, A. S. Corbet and C. B. Williams, "The relation between the number of species and the number of individuals in a random sample of an animal population", J. Anim. Ecol. 12 (1943), 42–58.
