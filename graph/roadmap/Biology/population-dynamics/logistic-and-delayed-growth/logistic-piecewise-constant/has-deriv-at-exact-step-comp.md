# Diagonal Jacobian entry of the exact one-step map of a coupled system

Let $b > 0$, and
let $A : \mathbb R \to \mathbb R$ be the frozen growth term of a density $x$ as a function of $x$,
the other densities held fixed, with derivative $A'$ (the partial derivative
$\partial A / \partial x$) at a point $x^* > 0$ where $x^* = \bar A / b$, $\bar A = A(x^*)$ (a
positive equilibrium of that component). Then the map $x \mapsto E_{A(x),b}(x)$ (`exactStep`), the
component's one-step map $x(n) \mapsto x(n + 1)$, has derivative
$e^{-\bar A} + A' \, \frac{1 - e^{-\bar A}}{b}$ at $x^*$ (its diagonal Jacobian entry), and this
derivative equals $e^{-\bar A}$ if and only if $A' = 0$.

## Sources

- F. Bozkurt, A. Yousef, D. Baleanu and J. Alzabut, "A mathematical model of the evolution and spread of pathogenic coronaviruses from natural host to human host", Chaos, Solitons & Fractals 138 (2020), 109931, Section 3, Eq. (6), the diagonal entry $a_{44}$ of the intermediate host, whose frozen term involves its own density. The formula for a general frozen term is derived here.
