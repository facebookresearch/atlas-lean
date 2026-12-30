# Least squared $L^2(-1,1)$ norm of a monic polynomial

For every natural number $n$ and every monic polynomial $p$ of degree $n$ with complex coefficients,

$$
\int_{-1}^{1}|p(x)|^2\,dx\ \ge\ \frac{2\cdot4^n}{(2n+1)\binom{2n}{n}^2},
$$

with equality exactly when $p$ is the monic Legendre polynomial $Q_n(x)=(-1)^n2^n\binom{2n}{n}^{-1}L_n\bigl(\tfrac{x+1}2\bigr)$, where $L_n$ is the $n$-th shifted Legendre polynomial. This is the classical least-squares extremal property of the Legendre polynomials, derived here.

## Depends on

- [Shifted Legendre polynomials](../../../NumberTheory/diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-polynomials.md): the shifted Legendre polynomials $L_n$ and their coefficients.

## Proof depends on

- [Orthogonality and $L^2$-norm of shifted Legendre polynomials](../../../NumberTheory/diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-orthogonality.md): $L_n$ is orthogonal on $[0,1]$ to every real polynomial of lower degree, and $\int_0^1L_n^2=1/(2n+1)$.
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the change-of-variables formula, for $x=2y-1$.
- [A polynomial over an integral domain has at most as many roots as its degree](../../zeros-of-polynomials/card-roots-le-degree.md): a nonzero polynomial has at most as many roots as its degree.
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): a continuous function on a compact set attains its minimum.
- [Lebesgue measure of a closed interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md): the Lebesgue measure of $[\alpha,\beta]$ is $\beta-\alpha$.
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): monotonicity of the integral.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
