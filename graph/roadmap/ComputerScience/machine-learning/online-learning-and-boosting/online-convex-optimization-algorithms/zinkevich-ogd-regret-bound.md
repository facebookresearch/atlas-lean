# Zinkevich's regret bound for projected online gradient descent

Let $K$ be a subset of a real inner product space $E$ with diameter at most $D$: $\|x - y\| \le D$ for all $x, y \in K$. Let $Q : E \to E$ take values in $K$ and satisfy $\|Q(y) - z\| \le \|y - z\|$ for every $y \in E$ and $z \in K$ (a [Pythagorean projection](online-convex-optimization-and-projected-ogd.md) onto $K$). For every round $t = 0, 1, \ldots$ let $f_t : E \to \mathbb{R}$ and $g_t : E \to E$ satisfy, for all $x, y \in K$,

$$f_t(x) + \langle g_t(x), y - x\rangle \le f_t(y) \qquad \text{and} \qquad \|g_t(x)\| \le G.$$

From $x_0 \in K$, let $x_{t+1} = Q(x_t - \eta_t\, g_t(x_t))$ be the iterates of [projected online gradient descent with step sizes](../anytime-online-gradient-descent/ogd-iter-varying.md) $\eta_t$. For $u \in K$ and an integer $T \ge 1$ write $R_T(u) = \sum_{t=0}^{T-1}(f_t(x_t) - f_t(u))$ for the regret. Then:

1. with $\eta_t = 1/\sqrt{t+1}$, $R_T(u) \le \frac{D^2\sqrt{T}}{2} + \left(\sqrt{T} - \frac12\right)G^2$;
2. if $D > 0$ and $G > 0$, with the constant step $\eta_t = D/(G\sqrt{T})$, $R_T(u) \le GD\sqrt{T}$.

## Sources

- Martin Zinkevich, "Online Convex Programming and Generalized Infinitesimal Gradient Ascent", Proceedings of the Twentieth International Conference on Machine Learning (ICML), 2003, Section 2, Algorithm 1 and Theorem 1. Theorem 1 gives the first bound in Euclidean space, with rounds starting at one and $\eta_t = t^{-1/2}$, for the Euclidean projection onto a nonempty closed bounded convex set and differentiable convex costs; the second bound is derived here by balancing the fixed-step estimate.
- Elad Hazan, "Introduction to Online Convex Optimization", MIT Press, 2022.
