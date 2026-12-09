# Bellman operator on bounded continuous functions

Given an infinite-horizon discounted dynamic programming problem $(X, \Gamma, F, \beta)$, the Bellman operator $T$ maps each bounded real function $f \in B(X)$ to the one-step supremum of current return plus discounted continuation value.

Let $(X, \Gamma, F, \beta)$ be an [infinite-horizon discounted dynamic programming problem](discounted-dynamic-programming-problem.md) with $X \subseteq \mathbb{R}^\ell$, $|F(x, y)| \le M$ on the graph $A$, and $\beta \in (0, 1)$. On the Banach space $B(X)$ of bounded real functions equipped with the supremum norm $\|f\|_\infty = \sup_{x \in X} |f(x)|$, the Bellman operator $T : B(X) \to B(X)$ is defined by

$$
(Tf)(x) = \sup_{y \in \Gamma(x)} \bigl\{ F(x, y) + \beta f(y) \bigr\}, \qquad x \in X.
$$

Because $\Gamma(x)$ is nonempty and $|F(x, y) + \beta f(y)| \le M + \beta \|f\|_\infty$, the supremum is finite and $Tf \in B(X)$ whenever $f \in B(X)$.

If in addition $F : X \times X \to \mathbb{R}$ is continuous on $X \times X$ and $\Gamma : X \to \mathcal{P}(X)$ is nonempty-, compact-valued, and continuous (both upper and lower hemicontinuous), then Berge's maximum theorem implies that the supremum is attained for every $x \in X$ and $T$ maps the closed subspace $C_b(X)$ of bounded continuous functions into itself.

## Depends on

- [Infinite-horizon discounted dynamic programming problem](discounted-dynamic-programming-problem.md)
- [Berge's maximum theorem: continuity of the value function](../../../../Topology/ordered-topological-spaces/hemicontinuity-of-set-valued-maps/berge-maximum-continuous-value.md)

## Proof depends on

- [Berge's maximum theorem: continuity of the value function](../../../../Topology/ordered-topological-spaces/hemicontinuity-of-set-valued-maps/berge-maximum-continuous-value.md)

## Sources

- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76), Section 4.2 (Assumptions 4.3–4.4 and Theorem 4.6, pp. 78–80).
