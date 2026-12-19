# Quadratic form of the mean-square projected Bellman error

Use the linear TD sampling law and the projected objective with nonsingular $C$.
Assume the reward of a draw has a finite mean, so that $b$ and the entries $R_s$ with $d_s>0$
are finite; the other entries of $R$ are arbitrary and affect neither side.
For every $\theta\in\mathbb R^n$,

$$
\operatorname{MSPBE}(\theta)
=\mathbb E[\delta(\theta)\phi]^\top C^{-1}\mathbb E[\delta(\theta)\phi]
=(b-A\theta)^\top C^{-1}(b-A\theta).
$$

## Depends on

- [Off-policy sampling for linear temporal-difference learning](off-policy-linear-td-sampling.md)
- [Mean-square projected Bellman error](mean-square-projected-bellman-error.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Inverse of a square matrix](../../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)

## Proof depends on

- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Sources

- R. S. Sutton, H. R. Maei, D. Precup, S. Bhatnagar, D. Silver, C. Szepesvári and E. Wiewiora, [*Fast Gradient-Descent Methods for Temporal-Difference Learning with Linear Function Approximation*](https://icml.cc/2009/papers/546.pdf), ICML 2009, conference PDF, §4, moment identities and the calculation of (5) before (7); §6, the expression for the expected TD update below (16).
