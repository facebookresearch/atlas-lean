# Exact discretization of a logistic equation with a piecewise constant argument

Let
$A$, $b$ and $n$ be real with $b > 0$, and let $x$ be continuous on $[n, n + 1]$ with right
derivative $x(t)\,(A - b\,x(t))$ at every $t \in [n, n + 1)$: the equation
$x' = x\,(A_n - b\,x)$ on $[n, n + 1)$ with the frozen growth term $A_n = A$. If $x(n) > 0$, then
$x(t) > 0$ for every $t \in [n, n + 1]$, and $x(n + 1) = E_{A,b}(x(n))$ (`exactStep`), that is,
$x(n + 1) = \frac{A\,x(n)}{b\,x(n) + (A - b\,x(n))\,e^{-A}}$ for $A \ne 0$ and
$x(n + 1) = \frac{x(n)}{1 + b\,x(n)}$ for $A = 0$.

## Sources

- F. Bozkurt, A. Yousef, D. Baleanu and J. Alzabut, "A mathematical model of the evolution and spread of pathogenic coronaviruses from natural host to human host", Chaos, Solitons & Fractals 138 (2020), 109931, Section 3, Eqs. (3)–(5): the positivity of solutions with positive initial values, and the difference system obtained from the Bernoulli equations, for the components of a five-class model. The case $A = 0$ and the uniqueness of the solution on an interval are derived here.
