# Exact one-step map of a logistic equation with a piecewise constant argument

For real
$A$, $b$ and $x$, the exact one-step map is $E_{A,b}(x) = \frac{A x}{b x + (A - b x) e^{-A}}$ for
$A \ne 0$ and $E_{0,b}(x) = \frac{x}{1 + b x}$, where a quotient by $0$ is read as $0$. For
$1 + b x \ne 0$, $E_{0,b}(x)$ is the limit of $E_{A,b}(x)$ as $A \to 0$ (`tendsto_exactStep`). For
$b > 0$ and $x > 0$, $E_{A,b}(x)$ is the value at time $n + 1$ of the solution of
$x'(t) = x(t)\,(A - b\,x(t))$ on $[n, n + 1]$ with $x(n) = x$ (`exactStep_of_hasDerivWithinAt`).

## Sources

- F. Bozkurt, A. Yousef, D. Baleanu and J. Alzabut, "A mathematical model of the evolution and spread of pathogenic coronaviruses from natural host to human host", Chaos, Solitons & Fractals 138 (2020), 109931, Section 3, Eq. (5), the one-step formula of each component. The value for $A = 0$ and its limit are derived here.
