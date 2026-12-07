# Gamma-half-convexity criterion for two-gene ODEs

This page asks how many equilibria and stable equilibria a two-gene switch can have for all synthesis rates. A two-gene switch is the planar ODE in which two genes mutually repress or mutually activate each other. The page gives a condition on the two regulation functions that answers this question.

**System.** For $\alpha, \beta > 0$ consider the planar ODE on $\mathbb{R}_+^2$, where $\mathbb{R}_+ = [0, \infty)$, $x$ and $y$ are the concentrations of the two gene products, and a dot is the time derivative:

$$
\dot x = \alpha f(y) - x, \qquad \dot y = \beta g(x) - y,
$$

Here $f, g \in C^3(\mathbb{R}_+, \mathbb{R}_+)$, the three times continuously differentiable maps from $\mathbb{R}_+$ to $\mathbb{R}_+$. They are both increasing (cooperative system, e.g. mutualism) or both decreasing (competitive system, e.g. the toggle switch of two mutually repressing genes), with $|f'|, |g'| > 0$ and at least one of $f, g$ bounded. Then every solution is bounded and converges to an equilibrium (the system is monotone), and equilibria are in bijection with fixed points of $x \mapsto \alpha f(\beta g(x))$. The system is monostable if it has exactly one stable equilibrium and bistable if it has exactly two stable equilibria.

**$\gamma^{1/2}$-convexity.** Let $I$ be an interval. A strictly monotone $f \in C^3(I)$ is *$\gamma^{1/2}$-convex* if $\gamma_f^{1/2} = 1/\sqrt{|f'|}$ is convex on $I$. Equivalently, $f' f''' \le \tfrac{3}{2} (f'')^2$, because $(|f'|^{-1/2})''=\tfrac14|f'|^{-5/2}\big(3(f'')^2-2f'f'''\big)$. The function $f$ is *$\gamma^{1/2}$-concave* if $1/\sqrt{|f'|}$ is concave. The strict versions use strict convexity or concavity.

**Theorem.**

1. If $f$ and $g$ are $\gamma^{1/2}$-convex and at least one is strictly $\gamma^{1/2}$-convex, then for every $\alpha, \beta > 0$ the system has at most three equilibria and is either monostable (one stable equilibrium) or bistable (exactly two stable equilibria).
2. If $f$ and $g$ are $\gamma^{1/2}$-concave and at least one is strictly $\gamma^{1/2}$-concave, then for every $\alpha, \beta > 0$ the system is monostable.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $F = \alpha f \circ \beta g$. A counting lemma says that if a $C^1$ map has $2n$ or more fixed points then $n$ of them satisfy $F' \le 1$ and $n$ satisfy $F' \ge 1$; when $F$ is positive and bounded, $2n$ fixed points force $n + 1$ with $F' \le 1$. If $\Psi \circ F'$ is strictly convex or concave for some $\Psi$ with $\Psi(1) = 1$, $\Psi \ge 1$ on $(-\infty, 1]$ and $\Psi \le 1$ on $[1, \infty)$, then $F$ has at most three fixed points. Taking $\Psi(s) = 1/\sqrt{|s|}$, the composition rule makes $\gamma^{1/2}_F$ strictly convex whenever $f, g$ are $\gamma^{1/2}$-convex and one strictly so; for monotone planar systems the stable equilibria are the outer two of three ordered equilibria and the middle one is a saddle. In the concave case $\gamma^{1/2}_F$ is concave and the fixed point is unique.

## Sources

- J. Guilberteau, C. Pouchol, N. Pouradier Duteil, "Monostability and bistability of biological switches", arXiv:2104.04227 (2021): Section 3, main theorem on at most bistability (announced as the main theorem in Section 1). <https://doi.org/10.48550/arXiv.2104.04227> Published version: Journal of Mathematical Biology 83 (2021) 65, <https://doi.org/10.1007/s00285-021-01687-y>.
