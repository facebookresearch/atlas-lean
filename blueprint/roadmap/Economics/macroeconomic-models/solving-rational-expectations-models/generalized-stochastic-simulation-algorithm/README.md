# Generalized stochastic simulation algorithm

The generalized stochastic simulation algorithm (GSSA) of Judd, Maliar and Maliar approximates a capital policy
function $K(k, a) \approx \Psi(k, a; b)$ by iterating on the fixed-point form of the Euler equation: simulate the model with
the current coefficients, evaluate the conditional expectation in the Euler equation at each simulated point by
quadrature, regress it on the basis functions, and damp the update $b^{(p+1)} = (1 - \xi)b^{(p)} + \xi\hat b$ until the
simulated capital path stops changing.

## Idea

Simulation concentrates the computation on the ergodic set, where the solution matters, but the regressions on
simulated data are badly conditioned and Monte Carlo integration is noisy. GSSA separates the steps so that each can be
improved independently: deterministic quadrature or monomial rules for the conditional expectation, and regression
methods that stay stable under near-collinearity, such as least squares on a truncated singular value decomposition.

## Statements

- [GSSA iteration](gssa-iteration.md)
- [Stochastic growth model for GSSA](stochastic-growth-model-for-gssa.md) — the model the algorithm solves
- [Euler equation as a fixed-point condition](euler-equation-as-a-fixed-point-condition.md) — the fixed-point form GSSA iterates on

## Sources

- K. L. Judd, L. Maliar and S. Maliar, "Numerically stable and accurate stochastic simulation approaches for solving dynamic economic models", *Quantitative Economics* 2(2):173–210, 2011, <https://doi.org/10.3982/QE14>, Sections 2 and 4.
