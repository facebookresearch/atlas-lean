# Differentiation of the interpolating polynomial

Let $n \ge 1$, let $x_0, \dots, x_n$ be distinct points, let $I$ be the smallest closed interval containing them, let $f$ be $n + 1$ times continuously differentiable on $I$, and let $Q_n$ be the polynomial of degree at most $n$ interpolating $f$ at the nodes, with Lagrange basis polynomials $l_0, \dots, l_n$. Then for each node $x_k$ there is $\xi_k$ in the interior of $I$ with

$$f'(x_k) = \sum_{j=0}^n f(x_j)\, l_j'(x_k) + \frac{f^{(n+1)}(\xi_k)}{(n + 1)!} \prod_{j \ne k} (x_k - x_j).$$

The sum is $Q_n'(x_k)$, a differentiation formula for $f'(x_k)$ from the values $f(x_0), \dots, f(x_n)$.

## Related topics

- [Error of polynomial interpolation](../polynomial-and-spline-interpolation/interpolation-error-formula.md)

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 3.7, Theorem 3.9, and Section 5.2, formulas (5.7)–(5.10), under $n + 1$ continuous derivatives with the remainder point between the extreme nodes. <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
