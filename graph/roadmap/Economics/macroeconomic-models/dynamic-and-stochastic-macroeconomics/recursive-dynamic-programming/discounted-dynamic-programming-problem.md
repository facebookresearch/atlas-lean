# Infinite-horizon discounted dynamic programming problem

An infinite-horizon stationary discounted dynamic programming problem specifies a state space $X$, a nonempty-valued feasibility correspondence, a bounded period return function, and a discount factor $\beta \in (0, 1)$, together with the associated sequential supremum value function.

Let $X \subseteq \mathbb{R}^\ell$ be a nonempty convex state space, let $\Gamma : X \to \mathcal{P}(X)$ satisfy $\Gamma(x) \neq \emptyset$ for every $x \in X$, and let its graph be $A = \{(x, y) \in X \times X : y \in \Gamma(x)\}$. Let $F : X \times X \to \mathbb{R}$ be bounded on $A$, with $\sup_{(x,y) \in A} |F(x, y)| \le M < \infty$, and let $\beta \in (0, 1)$.

For each initial state $x_0 \in X$, the set of feasible plans is

$$
\Pi(x_0) = \bigl\{ \{x_t\}_{t=0}^{\infty} \in X^{\mathbb{N}} : x_0 \text{ given and } x_{t+1} \in \Gamma(x_t) \text{ for all } t \ge 0 \bigr\}.
$$

Because $|F|$ is bounded by $M$ on $A$ and $0 < \beta < 1$, the discounted return series converges absolutely for every feasible plan, and the sequential supremum value function $v^* : X \to \mathbb{R}$ is defined by

$$
v^*(x_0) = \sup_{\{x_t\} \in \Pi(x_0)} \sum_{t=0}^{\infty} \beta^t F(x_t, x_{t+1}).
$$

In particular, $|v^*(x_0)| \le M / (1 - \beta)$ for every $x_0 \in X$, so $v^*$ is bounded on $X$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76), Sections 4.1–4.2 (Assumptions 4.1–4.4 and Equations (1)–(3), pp. 67–79).
