# Exact interpolability by a function class

A finite set of sampled triples $\{(x_i, g_i, f_i)\}_{i \in I}$ in $H \times H \times \mathbb{R}$ is $\mathcal{F}$-interpolable for a function class $\mathcal{F}$ on a real Hilbert space $H$ if some $f \in \mathcal{F}$ simultaneously matches every function value $f(x_i) = f_i$ and every gradient or subgradient $g_i$.

Let $H$ be a real Hilbert space, let $I$ be a finite index set, and let $\mathcal{F}$ be a class of proper functions $f \colon H \to \mathbb{R} \cup \{+\infty\}$. A finite collection of triples $S = \{(x_i, g_i, f_i)\}_{i \in I} \subset H \times H \times \mathbb{R}$ is called **$\mathcal{F}$-interpolable** if there exists a function $f \in \mathcal{F}$ such that for every $i \in I$:

$$
f(x_i) = f_i \qquad \text{and} \qquad g_i \in \partial f(x_i) \quad (\text{or } g_i = \nabla f(x_i) \text{ when } \mathcal{F} \text{ is a differentiable class}),
$$

where $\partial f(x_i)$ denotes the convex subdifferential when $\mathcal{F}$ consists of convex functions (reducing to $\{\nabla f(x_i)\}$ when $f$ is also Fréchet differentiable), and for smooth nonconvex classes such as $\mathcal{F}_{-L, L}(H)$ the gradient condition is $g_i = \nabla f(x_i)$ directly.

A finite system of algebraic inequalities on the data $\{(x_i, g_i, f_i)\}_{i \in I}$ is a **necessary and sufficient interpolation condition** for $\mathcal{F}$ when $S$ satisfies the inequalities if and only if $S$ is $\mathcal{F}$-interpolable. Because any black-box first-order method observes a function only through finitely many queries $(x_i, g_i, f_i)$ together with an optimality pair $(x_\star, 0, f_\star)$, necessary and sufficient interpolation conditions replace an infinite-dimensional functional constraint $f \in \mathcal{F}$ by an exact finite-dimensional feasibility constraint without relaxation.

## Depends on

- [The class of smooth strongly convex functions](smooth-strongly-convex-function-class.md)
- [Subdifferential of a convex function](../../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Proof depends on

- [The class of smooth strongly convex functions](smooth-strongly-convex-function-class.md)
- [Subdifferential of a convex function](../../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Definition 2, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," *SIAM Journal on Optimization* 27(3):1283–1313, 2017, Section 2, [doi:10.1137/16M108104X](https://doi.org/10.1137/16M108104X).
