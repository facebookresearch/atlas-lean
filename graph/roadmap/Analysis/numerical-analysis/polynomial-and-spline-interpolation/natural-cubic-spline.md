# Natural cubic spline

Let $t_0 < t_1 < \cdots < t_n$, $n \ge 1$, be real knots and let $y_0, \dots, y_n$ be real numbers. A function $s : \mathbb{R} \to \mathbb{R}$ is a *natural cubic spline* with knots $t_0, \dots, t_n$ that interpolates the data $y_i$ if there are real polynomials $s_0, \dots, s_{n-1}$ of degree at most $3$ such that

- on each interval $[t_i, t_{i+1}]$, $s$ agrees with $s_i$;
- $s(t_i) = y_i$ for $0 \le i \le n$;
- $s_{i-1}(t_i) = s_i(t_i)$, $s_{i-1}'(t_i) = s_i'(t_i)$ and $s_{i-1}''(t_i) = s_i''(t_i)$ for $1 \le i \le n - 1$;
- $s_0''(t_0) = s_{n-1}''(t_n) = 0$.

Nothing is required of $s$ outside $[t_0, t_n]$.

## Remarks

Levy (Section 3.10.1) takes a function $s : [a, b] \to \mathbb{R}$ with $a = t_0$ and $b = t_n$: such a function is a natural cubic spline in his sense exactly when an extension of it to $\mathbb{R}$, any one, is one here, since nothing is required outside $[a, b]$. Without the end conditions (3.57), $s''(a) = s''(b) = 0$, it is a *cubic spline*, conditions (3.52)–(3.54): the agreement with the pieces, the interpolation and the continuity of $s$, $s'$ and $s''$ on $[a, b]$. The interpolation and smoothness conditions are $4n - 2$ linear equations for the $4n$ coefficients of $s_0, \dots, s_{n-1}$; the two natural end conditions fix the remaining freedom.

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 3.10.1, the definition of a cubic spline with conditions (3.52)–(3.54), the count of equations that follows, and the natural end conditions (3.57). <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
