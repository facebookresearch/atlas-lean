# Composite trapezoidal rule

For a function $f : \mathbb{R} \to \mathbb{R}$, a natural number $N$ and real numbers $a, b$, the composite trapezoidal rule with $N$ subintervals is

$$T_N(f; a, b) = \frac{b - a}{N} \left( \frac{f(a) + f(b)}{2} + \sum_{k=0}^{N-2} f\Bigl(a + (k + 1)\frac{b - a}{N}\Bigr) \right),$$

that is, $h \bigl(\tfrac12 f(x_0) + f(x_1) + \dots + f(x_{N-1}) + \tfrac12 f(x_N)\bigr)$ with $h = (b - a)/N$ and nodes $x_j = a + jh$, which uses $N + 1$ evaluations of $f$. The conventions of the definition matter at the edges: the sum runs over $k < N - 1$ with truncated subtraction, so it is empty for $N = 0$ and $N = 1$, and division by $N = 0$ gives $0$, so $T_0(f; a, b) = 0$. The order of $a$ and $b$ is not assumed, and $T_N(f; a, a) = 0$.

## Related topics

- [Error of the composite midpoint rule](../numerical-quadrature/composite-midpoint-rule-error.md)
- [Euler–Maclaurin formula](../../../asymptotic-analysis/euler-maclaurin-formula-and-bernoulli-kernels/euler-maclaurin-formula.md)

## Sources

- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 5.6, Numerical integration (the trapezoid formula). <https://fncbook.com/integration>
