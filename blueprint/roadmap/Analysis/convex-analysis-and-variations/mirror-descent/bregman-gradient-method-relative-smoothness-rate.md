# Rate of the Bregman gradient method under relative smoothness

Let $X \subseteq \mathbb{R}^n$ be a nonempty compact convex set, and let $X^o$ be its relative interior: the set of $x \in X$ having a neighborhood $U$ in $\mathbb{R}^n$ such that $U \cap \operatorname{aff} X \subseteq X$, where $\operatorname{aff} X$ is the smallest affine subspace containing $X$. Let $\omega \colon \mathbb{R}^n \to \mathbb{R}$ be convex on $X$ and differentiable at every point of $X^o$, with derivative $\omega' = D\omega$ there, and let $V_y(x) = \omega(x) - \omega(y) - \omega'(y)(x - y)$ be its [Bregman divergence](bregman.md), for $x \in X$ and $y \in X^o$. Let $f \colon \mathbb{R}^n \to \mathbb{R}$ be convex on $X$ and differentiable at every point of $X^o$, and let $\gamma > 0$ be such that

$$f(x) \le f(y) + Df(y)(x - y) + \gamma\, V_y(x) \qquad \text{for all } x \in X,\ y \in X^o.$$

Let $x_0, x_1, x_2, \ldots \in X^o$ be iterates of the Bregman gradient method: each $x_{t+1}$ minimizes $x \mapsto f(x_t) + Df(x_t)(x - x_t) + \gamma\, V_{x_t}(x)$ over $X$. Let $x^\star$ minimize $f$ over $X$.

**Theorem.**

1. $f(x_{t+1}) \le f(x_t)$ for every $t \ge 0$.
2. For every $N \ge 1$,

    $$\sum_{t=1}^{N} \bigl(f(x_t) - f(x^\star)\bigr) \le \gamma\, V_{x_0}(x^\star),$$

    and hence $f(x_N) - f(x^\star) \le \gamma\, V_{x_0}(x^\star) / N$.

The condition on $f$, which the source calls condition (8), is weaker than a Lipschitz gradient: it bounds the gap between $f$ and its linearization by the Bregman divergence instead of by a squared norm. For the Euclidean $\omega(x) = \tfrac12 \|x\|_2^2$ the method is projected gradient descent with step $1/\gamma$. The iterates are assumed to stay in $X^o$, where the source evaluates the divergence $V_{x_t}$; the source assumes $f$ and $\omega$ differentiable, and its proof uses derivatives only at the iterates, which is how this page states the hypothesis, so that distance-generating functions such as the entropy, differentiable only in the relative interior of the simplex, are covered.

**Proof.** The function minimized at step $t$ is convex on $X$ and differentiable at $x_{t+1} \in X^o$, so the optimality criterion gives

$$\bigl(Df(x_t) + \gamma(\omega'(x_{t+1}) - \omega'(x_t))\bigr)(u - x_{t+1}) \ge 0$$

for all $u \in X$, and the three-point identity rewrites this as

$$Df(x_t)(x_{t+1} - u) \le \gamma\bigl(V_{x_t}(u) - V_{x_{t+1}}(u) - V_{x_t}(x_{t+1})\bigr).$$

With the condition on $f$ at $(x_{t+1}, x_t)$ and the first-order inequality $f(x_t) + Df(x_t)(u - x_t) \le f(u)$ of the convex $f$,

$$f(x_{t+1}) \le f(u) + \gamma\bigl(V_{x_t}(u) - V_{x_{t+1}}(u)\bigr) \qquad \text{for all } u \in X.$$

Taking $u = x_t$ gives part 1, because $V_{x_{t+1}}(x_t) \ge 0$ by the first-order inequality for the convex $\omega$. Taking $u = x^\star$ and summing over $t = 0, \dots, N-1$ telescopes to the sum bound, since $V_{x_N}(x^\star) \ge 0$; by part 1 the last iterate is the best, which gives the rate.

## Depends on

- [Bregman divergence (prox-function) of a distance-generating function](bregman.md)

## Proof depends on

- [Three-point identity for Bregman divergences](bregman-three-point.md)
- [Optimality criterion for convex problems](../first-order-conditions-for-convexity/is-min-on-iff-forall-fderiv-nonneg.md)
- [First-order condition for convexity](../first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Section 2.2 (problem (4), the generalized gradient method (7), the Bregman divergence and condition (8), Theorem 3, Lemmas 4 and 5) and Section 3 (Lemmas 8 and 9, Corollary 10 and the proofs).
