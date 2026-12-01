# Divided differences

Let $n \ge 0$, let $x_0, \dots, x_n$ be distinct real numbers and let $f \colon \mathbb{R} \to \mathbb{R}$ be any function. For $0 \le j \le n$ let

$$Q_j(x) = \sum_{i=0}^{j} f(x_i) \prod_{0 \le k \le j,\ k \ne i} \frac{x - x_k}{x_i - x_k}$$

be the Lagrange interpolant of $f$ at $x_0, \dots, x_j$. The *$j$-th order divided difference* $f[x_0, \dots, x_j]$ is the coefficient of $x^j$ in $Q_j$.

## Remarks

- **Leading coefficient.** If $Q$ is a real polynomial of degree at most $j$ with $Q(x_i) = f(x_i)$ for $0 \le i \le j$, then $f[x_0, \dots, x_j]$ is the coefficient of $x^j$ in $Q$: $Q_j$ is such a polynomial, and two of them agree, since their difference has degree at most $j$ and $j + 1$ zeros. Proved: the first clause of the type of `Lagrange.dividedDifferences`. Levy reads $f[x_0, \dots, x_n]$ as the coefficient of $x^n$ in the interpolating polynomial $Q_n$ in the proof of Lemma 3.7 (Section 3.6, p. 29); see also Section 3.5, item 3 and (3.22), p. 27.
- **Newton form.** For every real $t$, the value at $t$ of the [Lagrange interpolant](../../approximation-theory/lagrange-interpolation/eval-interpolant.md) of $f$ at $x_0, \dots, x_n$ is $Q_n(t) = \sum_{j=0}^{n} f[x_0, \dots, x_j] \prod_{i<j} (t - x_i)$, the product being $1$ for $j = 0$: the divided differences are the coefficients of [Newton's form](newton-form-of-the-interpolating-polynomial.md) of the interpolating polynomial. Proved: the second clause of the type of `Lagrange.dividedDifferences`. Levy defines the divided differences as these coefficients, $a_0 = f(x_0)$ and $a_j = \bigl(f(x_j) - Q_{j-1}(x_j)\bigr) / \prod_{k<j} (x_j - x_k)$ for $1 \le j \le n$ (Section 3.3, (3.6)–(3.7), p. 22; Section 3.6, (3.23)–(3.24), p. 28).
- **First values.** $f[x_0] = f(x_0)$ and, when $n \ge 1$, $f[x_0, x_1] = \bigl(f(x_1) - f(x_0)\bigr)/(x_1 - x_0)$ (Levy, Section 3.3, p. 22). Proved: `Lagrange.dividedDifferences_zero` and `Lagrange.dividedDifferences_one`.

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 3.3, (3.6)–(3.7), p. 22 (Newton's form); Section 3.5, item 3 and (3.22), p. 27; Section 3.6, definition (3.23) and (3.24), p. 28, and the proof of Lemma 3.7, p. 29. <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
