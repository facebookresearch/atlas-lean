# ε-subgradients of a lower semicontinuous convex function exist

Let $X$ be a real normed space and let $f : X \to (-\infty, \infty]$ be convex, lower semicontinuous (every sublevel set $\{x : f(x) \le r\}$, $r \in \mathbb{R}$, is closed) and proper (not identically $+\infty$). Then for every $x$ with $f(x) < \infty$ and every $\varepsilon > 0$, the ε-subdifferential $\partial_\varepsilon f(x)$ is nonempty.

Convexity of $f$ in the inequality form $f((1-t)x + ty) \le (1-t)f(x) + tf(y)$ is the same as convexity of $\{(x, r) : f(x) \le r\}$, the form the Fenchel–Moreau page uses. By the Fenchel–Moreau theorem $f(x) = \sup_{x^*} \bigl(\langle x, x^* \rangle - f^*(x^*)\bigr)$, a finite number, so some $x^*$ has $f^*(x^*) < \langle x, x^* \rangle - f(x) + \varepsilon$; since $f^*(x^*) \ge \langle z, x^* \rangle - f(z)$ for every $z$, this $x^*$ is an ε-subgradient at $x$.

## Depends on

- [ε-subdifferential of a convex function](epsilon-subdifferential.md)

## Proof depends on

- [Fenchel–Moreau theorem](../fenchel-moreau-theorem/fenchel-moreau.md)
- [Fenchel conjugate](../fenchel-moreau-theorem/fenchel-conj.md)

## Sources

- A. Brøndsted and R. T. Rockafellar, "On the subdifferentiability of convex functions", *Proceedings of the American Mathematical Society* 16(4) (1965), 605–611, <https://doi.org/10.1090/S0002-9939-1965-0178103-8>: Section 3, the statement after (3.1) that $\partial_\varepsilon f(x)$ is nonempty for $\varepsilon > 0$ and $x \in \operatorname{dom} f$ when $f$ is lower semicontinuous, proper and convex (p. 608).
