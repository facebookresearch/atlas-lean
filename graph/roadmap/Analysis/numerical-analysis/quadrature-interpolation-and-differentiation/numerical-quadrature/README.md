# Numerical quadrature

Quadrature rules $\int_a^b f(x) w(x)\, dx \approx \sum_i A_i f(x_i)$: interpolatory rules and their exactness, the error of the midpoint, trapezoidal and Simpson rules and of their composite forms, and Gaussian quadrature, whose nodes are the zeros of orthogonal polynomials, with its exactness to degree $2n + 1$, positive weights, error formula and convergence.

The composite trapezoidal rule $T_N(f; a, b) = h\bigl(\tfrac12 f(a) + f(a + h) + \dots + f(b - h) + \tfrac12 f(b)\bigr)$, $h = (b - a)/N$. For $N \ge 1$ and a twice continuously differentiable integrand its error is at most $|b - a|^3 \max|f''| / (12 N^2)$ ([`trapezoidal_error_le_of_c2`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/TrapezoidalRule.lean#L252 "trapezoidal_error_le_of_c2") in Mathlib); for a periodic integrand that extends analytically to a strip the error decays geometrically in $N$.

## Quadrature rules

- [Quadrature rule](quadrature-rule.md)
- [Interpolatory quadrature rules](interpolatory-quadrature.md)
- [Peano kernel theorem](peano-kernel-theorem.md)
- [Error of the midpoint rule](midpoint-rule-error.md)
- [Error of the composite midpoint rule](composite-midpoint-rule-error.md)
- [Composite trapezoidal rule](trapezoidal-integral.md)
- [The error of the nonuniform periodic trapezoid rule is $\int v'f'$ for the piecewise quadratic kernel $v(x_j+z)=z(h_j-z)/2$](error-identity-of-the-nonuniform-periodic-trapezoid-rule.md)
- [A deterministic adaptive algorithm cannot beat $\sup|S(f)|$ over the functions of a symmetric class that vanish at the nodes it takes on zero data](lower-bound-for-adaptive-algorithms-from-opposite-functions.md)
- [Optimal quadrature on a circle with a squared-derivative budget](optimal-circle-quadrature-with-a-derivative-budget.md)
- [Contour error of the trapezoidal rule](contour-error-of-the-trapezoidal-rule/README.md)
- [Periodicity of a holomorphic function on a strip from the real line](periodicity-of-a-holomorphic-function-on-a-strip.md)
- [Trapezoidal error bound on an inner rectangle for a periodic integrand](trapezoidal-error-bound-on-an-inner-rectangle.md)
- [Geometric convergence of the trapezoidal rule for periodic analytic functions](geometric-convergence-of-the-trapezoidal-rule-for-periodic-analytic-functions.md)
- [Error of Simpson's rule](simpson-rule-error.md)
- [Error of the composite Simpson rule](composite-simpson-rule-error.md)

## Gaussian quadrature

- [Orthogonal polynomial for a weight](orthogonal-polynomial-for-a-weight.md)
- [Zeros of orthogonal polynomials](zeros-of-orthogonal-polynomials.md)
- [Gaussian quadrature](gaussian-quadrature.md)
- [Gaussian quadrature is exact to degree 2n + 1](gaussian-quadrature-is-exact-to-degree-2n-plus-1.md)
- [The weights of Gaussian quadrature are positive](gaussian-quadrature-weights-are-positive.md)
- [Error of Gaussian quadrature](gaussian-quadrature-error.md)
- [Convergence of Gaussian quadrature](convergence-of-gaussian-quadrature.md)

## Weighted quadrature rules

- [Integrability from a nonzero Bochner integral](integrable-weight.md)
- [Weighted Integral eq set Integral](weighted-integral-eq-set-integral.md)
- [Weight functions and exactness](weight-functions-and-exactness/README.md)
- [Integrable eval mul weight](integrable-eval-mul-weight.md)
- [Exact Up To iff moments](exact-up-to-iff-moments.md)

## Related topics

- [Polynomial and spline interpolation](../polynomial-and-spline-interpolation/README.md): the interpolation error formulas behind the quadrature errors.
- [Orthogonal polynomials and polynomial sequences](../../../../Algebra/orthogonal-polynomials/README.md)
- [Euler–Maclaurin formula](../../../asymptotic-analysis/euler-maclaurin-formula-and-bernoulli-kernels/euler-maclaurin-formula.md)
- [Numerical differentiation](../numerical-differentiation/README.md): Richardson extrapolation, which applied to the trapezoidal rule gives Romberg integration.
