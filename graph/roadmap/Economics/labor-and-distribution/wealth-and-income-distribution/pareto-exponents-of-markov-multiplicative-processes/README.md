
# Pareto exponents of Markov multiplicative processes

For a Markov multiplicative process with reset in which sizes grow by random factors depending on a finite Markov state and reset at random times, the stationary moment generating function $\mathbb E[S^z]$ equals $r\, \varpi^\top (I - A(z))^{-1} \mathbf 1$, where $r$ is the probability of reset and $\varpi$ the distribution of types at reset, whenever the spectral radius of the matrix $A(z)$ (combining type transitions, survival probabilities, and growth-rate moment generating functions) is strictly less than one; under the source's Assumption 1, $\rho(A(z)) = 1$ has at most one positive solution.

## Idea

Since a reset restarts size at $1$, a stationary size is a product of the growth factors accumulated since the last reset. With one type, the number of those factors is geometric, so the moment generating function is a geometric series in $\upsilon\psi(z)$, which blows up exactly where $\upsilon\psi(z)$ reaches one. With several types, the series becomes a matrix geometric series in $A(z)$.

## Statements

- [The stationary moment generating function](the-stationary-moment-generating-function.md)
- [The single-type stationary distribution and its moments](the-single-type-process-is-a-geometric-product.md)
- [The single-type exponent equation](the-single-type-exponent-equation.md)
- [The spectral radius equation has at most one positive root](the-spectral-radius-equation-has-at-most-one-positive-root.md)
- [Markov multiplicative process with reset](markov-multiplicative-process-with-reset.md): the definitions

## Sources
- B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models driven by Markov multiplicative processes", *Econometrica* 90(4):1811–1833, 2022, <https://doi.org/10.3982/ECTA17984>
