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

## Remarks

The source's claims beyond the statement above. Equivalently, $f$ is $\gamma^{1/2}$-convex iff $f'(x) f'(y) \le \big(\tfrac{f(x) - f(y)}{x - y}\big)^2$ for all $x \ne y$; the class is closed under composition, and $f$ is $\gamma^{1/2}$-convex iff $f^{-1}$ is $\gamma^{1/2}$-concave (Guilberteau, Pouchol and Pouradier Duteil 2021, Section 3.2, Proposition 5 and the non-local and inverse characterizations). The source's summary list in Section 3 prints the derivative condition as $f'f^{(3)}\le(f'')^2$, without the factor $\tfrac32$ that its definition has. Hill functions $z \mapsto 1/(1 + z^a)$ with $a\ge1$ are $\gamma^{1/2}$-convex, strictly for $a>1$; for $a=1$ the Hill function is both $\gamma^{1/2}$-convex and $\gamma^{1/2}$-concave but neither strictly (Section 3.2, Example 2 and the remark after it). The same holds for shifted Hill functions $(1+\lambda z^a)/(1+z^a)$ with $\lambda\in[0,1)$ (Section 1 and Section 4.2.2). In the bistable case the two stable equilibria are the outer two of the three ordered equilibria, and the middle one is a saddle (Guilberteau, Pouchol and Pouradier Duteil 2021, Section 1, text of Fig. 2, and Section 2.1).

## Sources

- J. Guilberteau, C. Pouchol, N. Pouradier Duteil, "Monostability and bistability of biological switches", arXiv:2104.04227 (2021): Section 1 (model, Theorem 1 and Fig. 2), Section 2.1 (ordering of stable points), Section 3.2 (definition and properties of $\gamma^{1/2}$-convex functions, Proposition 5, Example 2), Section 3, Theorem 2 (restatement and proof of Theorem 1), Section 4.2.2 (shifted Hill functions). <https://doi.org/10.48550/arXiv.2104.04227> Published version: Journal of Mathematical Biology 83 (2021) 65, <https://doi.org/10.1007/s00285-021-01687-y>.
