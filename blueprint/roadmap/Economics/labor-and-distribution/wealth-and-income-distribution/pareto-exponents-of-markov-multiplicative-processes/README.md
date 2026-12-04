
# Pareto exponents of Markov multiplicative processes

Beare and Toda show that in models where sizes such as wealth grow by random factors that depend on a finite Markov state, and are reset at random times, the stationary distribution has a Pareto upper tail. Its exponent is the positive solution of $\rho(A(z)) = 1$, where $A(z)$ combines the type transitions, the survival probabilities and the moment generating functions of growth rates. Here the process is defined, and the single-type case is solved completely: the stationary law is a geometric product of growth rates, with an explicit moment generating function and a unique exponent. For the general case, the shape of the spectral radius and the stationary moment generating function are stated with their proofs not yet broken down into graph pages. The source's main theorem (its Theorem 1), its nonlattice strengthening (its Theorem 2), the lower tail and its applications are planned statements of this card, still to break down.

## Idea

Since a reset restarts size at $1$, a stationary size is a product of the growth factors accumulated since the last reset. With one type, the number of those factors is geometric, so the moment generating function is a geometric series in $\upsilon\psi(z)$, which blows up exactly where $\upsilon\psi(z)$ reaches one. With several types, the series becomes a matrix geometric series in $A(z)$.

## Statements

- [The stationary moment generating function](the-stationary-moment-generating-function.md)
- [The single-type process is a geometric product](the-single-type-process-is-a-geometric-product.md)
- [The single-type exponent equation](the-single-type-exponent-equation.md)
- [The spectral radius equation has at most one positive root](the-spectral-radius-equation-has-at-most-one-positive-root.md)
- [Markov multiplicative process with reset](markov-multiplicative-process-with-reset.md): the definitions

## Sources
- B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models driven by Markov multiplicative processes", *Econometrica* 90(4):1811–1833, 2022, <https://doi.org/10.3982/ECTA17984>
