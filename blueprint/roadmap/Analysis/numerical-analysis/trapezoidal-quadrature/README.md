# Trapezoidal quadrature

The composite trapezoidal rule $T_N(f; a, b) = h\bigl(\tfrac12 f(a) + f(a + h) + \dots + f(b - h) + \tfrac12 f(b)\bigr)$, $h = (b - a)/N$. For $N \ge 1$ and a twice continuously differentiable integrand its error is at most $|b - a|^3 \max|f''| / (12 N^2)$ ([`trapezoidal_error_le_of_c2`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/TrapezoidalRule.lean#L252 "trapezoidal_error_le_of_c2") in Mathlib); for a periodic integrand that extends analytically to a strip the error decays geometrically in $N$.

- [Composite trapezoidal rule](trapezoidal-integral.md)
- [Geometric convergence of the trapezoidal rule for periodic analytic functions](geometric-convergence-of-the-trapezoidal-rule-for-periodic-analytic-functions.md)

## Related topics

- [Numerical quadrature](../numerical-quadrature/README.md): the midpoint, Simpson and Gaussian rules.
- [Euler–Maclaurin formula](../../asymptotic-analysis/euler-maclaurin-formula.md)
- [Numerical differentiation](../numerical-differentiation/README.md): Richardson extrapolation, which applied to the trapezoidal rule gives Romberg integration.
