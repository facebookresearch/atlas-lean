# Invasion speed of a trait in a spatially advancing F-KPP population

**Setting.** Let $\omega$ be a Fisher–KPP front of speed $\sqrt2$: a twice differentiable solution of $\tfrac12\omega'' + \sqrt2\,\omega' + \omega(1 - \omega) = 0$ with $0 < \omega < 1$, $\omega \to 1$ at $-\infty$ and $\omega \to 0$ at $+\infty$. Take the advancing population to be $v(t, x) = \omega(x + a - \sqrt2\, t)$. Let $1 > \tilde\gamma > \tilde\beta > 0$, and let the trait density $w$ be bounded and nonnegative for $t > 0$, continuous there and twice differentiable in $x$, with

$$\partial_t w = \tfrac12\partial_{xx} w + \bigl(1 - \tilde\beta - (1 - \tilde\gamma)v - \tilde\gamma w\bigr)w \qquad (t > 0),$$

$w(0, x) = (1 - \tilde\beta/\tilde\gamma)\mathbf 1_{x \le 0}$ for every $x$, and $w(t, x) \to (1 - \tilde\beta/\tilde\gamma)\mathbf 1_{x \le 0}$ as $t \downarrow 0$ for every $x \ne 0$.

**Theorem.** Let $a \ge 0$ and

$$u_c = \max\left(\sqrt2 - \frac{\tilde\beta}{\sqrt2\,\tilde\gamma}\Bigl(1 + \sqrt{1 - \tilde\gamma}\Bigr),\; \sqrt{2(\tilde\gamma - \tilde\beta)}\right).$$

For all sufficiently small $\delta > 0$ there are constants $C_1, C_2 > 0$ such that for all large $t$,

$$w(t, u_c t - C_1\log t) > \delta \quad\text{and}\quad w(t, u_c t + C_2\log t + z) < 1/t \ \ \text{for all } z > 0.$$

For each fixed $\tilde\gamma$, every sufficiently small $\tilde\beta > 0$ gives $u_c > \sqrt{2(\tilde\gamma - \tilde\beta)}$, the carrying-capacity resident speed.

## Sources

- Anton Bovier and Lisa Hartung, "The speed of invasion in an advancing population", Journal of Mathematical Biology 87 (2023), 56, <https://doi.org/10.1007/s00285-023-01989-3>; numbering as in arXiv:2204.11072: Theorem 2.1 and Section 2.
