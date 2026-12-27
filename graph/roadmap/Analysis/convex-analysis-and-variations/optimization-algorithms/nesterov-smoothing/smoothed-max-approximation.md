# Uniform approximation by the smoothed function

Let $Q \subseteq F$ be compact, $d$ upper semicontinuous on $Q$ with $d \ge 0$ on $Q$, $\varphi : F \to \mathbb{R}$ arbitrary, $\mu \ge 0$, and $D = \sup_{u \in Q} d(u)$. Then for every $x \in E$,

$$
f_\mu(x) \le f_0(x) \le f_\mu(x) + \mu D,
$$

where $f_\mu$ is the [smoothed max-type function](smoothed-max.md). No condition on $\varphi$ and no nonemptiness of $Q$ is needed: since $0 \le d \le D$ on $Q$, the values at $0$ and at $\mu$ are bounded above together, and when they are not, both suprema are $0$ by the convention for suprema in $\mathbb{R}$; for empty $Q$ every supremum is $0$. The source's inequality (2.7) is the special case: there $Q$ is bounded, closed and convex in a finite-dimensional space, $\varphi$ is continuous and convex, and $d$ is a prox-function (continuous and strongly convex with $\min_Q d = 0$, so $d \ge 0$). Combined with the Lipschitz bound $\|A\|^2/(\mu\sigma)$ on $\nabla f_\mu$ and an optimal method for smooth functions, the choice $\mu \sim \varepsilon/D$ gives an $\varepsilon$-solution of $\min f_0$ in $O(1/\varepsilon)$ iterations instead of the $O(1/\varepsilon^2)$ of subgradient methods (Theorem 3 of the source).

## Background

- [Nesterov's smoothed max-type function](smoothed-max.md): the definition, as a supremum over a compact set.

## Sources

- Yu. Nesterov, *Smooth minimization of non-smooth functions*, Math. Program. 103 (2005) 127–152, inequality (2.7).
