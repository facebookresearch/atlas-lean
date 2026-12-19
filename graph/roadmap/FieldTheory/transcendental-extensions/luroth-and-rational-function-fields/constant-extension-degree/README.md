# Degree of a rational function field after extending the constants

For an algebraic field extension $K/k$, include $k(X)$ in $K(X)$ by including the coefficients and keeping
the indeterminate $X$ fixed. Then $[K(X):k(X)]=[K:k]$, as cardinal dimensions; the extension may be
infinite-dimensional, and it need not be separable.

## Idea

Adjoining the same indeterminate to both fields does not change how many independent constants are needed. For
polynomial rings this holds in general: over a commutative ring without zero divisors, the rank of $S[X]$ over
$R[X]$ is the rank of $S$ over $R$. Mathlib's proof of the rational function field statement rewrites with this
polynomial ring statement. For example, $\mathbb C(X)$ has degree $2$ over
$\mathbb R(X)$, as $\mathbb C$ has over $\mathbb R$.

## Statements

- [Degree of a rational function field after extending the constants](rational-function-constant-extension-degree.md)
- [Module rank after adjoining a polynomial indeterminate](polynomial-coefficient-rank.md), used in Mathlib's proof
  of the main statement.
