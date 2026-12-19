# Differentiation of the interpolating polynomial

Let $n \ge 1$, let $s$ be a set of $n + 1$ distinct real nodes with least element $a$ and greatest element $b$, where $a < b$, and let $f$ be $n + 1$ times continuously differentiable on $[a, b]$, its derivatives taken within $[a, b]$ (one-sided at $a$ and $b$). For a node $y \in s$ let $l_y$ be its [Lagrange basis polynomial](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md). Then for each node $x \in s$ there is $\xi \in (a, b)$ with

$$f'(x) = \sum_{y \in s} f(y)\, l_y'(x) + \frac{f^{(n+1)}(\xi)}{(n + 1)!} \prod_{y \in s,\ y \ne x} (x - y).$$

## Remarks

The source's claims beyond the statement above. The source derives such formulas by differentiating the interpolant: the sum $\sum_{y \in s} f(y)\, l_y'(x)$ is the derivative at $x$ of the [Lagrange interpolant](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md), the polynomial of degree at most $n$ that interpolates $f$ at the nodes, so the identity gives a differentiation formula for $f'(x)$ from the values of $f$ at the nodes (Levy, 2021, §5.2, (5.7)–(5.10)).

## Related topics

- [Error of polynomial interpolation](../polynomial-and-spline-interpolation/interpolation-error-formula.md)

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 3.7, Theorem 3.9, and Section 5.2, formulas (5.7)–(5.10), under $n + 1$ continuous derivatives with the remainder point between the extreme nodes. <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
