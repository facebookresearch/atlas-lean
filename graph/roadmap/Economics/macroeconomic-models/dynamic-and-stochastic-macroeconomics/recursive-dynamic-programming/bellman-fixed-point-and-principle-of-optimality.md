# Bellman fixed point and the principle of optimality

In a continuous bounded discounted dynamic programming problem, the Bellman operator has a unique bounded continuous fixed point $v$, which coincides with the sequential supremum value function $v^*$ and generates optimal plans via its maximizer correspondence.

Let $(X, \Gamma, F, \beta)$ be an [infinite-horizon discounted dynamic programming problem](discounted-dynamic-programming-problem.md) where $X \subseteq \mathbb{R}^\ell$ is convex, $F : X \times X \to \mathbb{R}$ is bounded on $A$ and continuous on $X \times X$, $\Gamma : X \to \mathcal{P}(X)$ is nonempty-, compact-valued, and continuous (both upper and lower hemicontinuous), and $\beta \in (0, 1)$. Let $T : C_b(X) \to C_b(X)$ be the [Bellman operator](bellman-operator-on-bounded-functions.md).

**Theorem (Stokey–Lucas–Prescott Theorems 4.2–4.6).**

1. $T$ is a $\beta$-contraction on the complete metric space $(C_b(X), \|\cdot\|_\infty)$ and has a unique fixed point $v \in C_b(X)$, with $\|T^n f_0 - v\|_\infty \le \beta^n \|f_0 - v\|_\infty$ for every $f_0 \in C_b(X)$ and $n \ge 0$.
2. The unique fixed point satisfies $v(x) = v^*(x)$ for every $x \in X$.
3. The optimal policy correspondence

    $$
    G(x) = \arg\max_{y \in \Gamma(x)} \bigl\{ F(x, y) + \beta v(y) \bigr\}
    $$

    is nonempty-, compact-valued, and upper hemicontinuous on $X$.
4. A feasible plan $\{x_t\} \in \Pi(x_0)$ achieves $v^*(x_0)$ if and only if $x_{t+1} \in G(x_t)$ for every $t \ge 0$.

**Proof sketch.** $T$ preserves $C_b(X)$ by Berge's maximum theorem and satisfies Blackwell's monotonicity and discounting conditions, so Banach's contraction mapping theorem yields a unique fixed point $v \in C_b(X)$ and geometric convergence of iterates. Boundedness of $v$ gives $\lim_{t \to \infty} \beta^t v(x_t) = 0$ along every feasible plan, establishing $v = v^*$ and the characterization of optimal plans by telescoping. Upper hemicontinuity and compactness of $G$ follow from Berge's maximum theorem.

## Depends on

- [Infinite-horizon discounted dynamic programming problem](discounted-dynamic-programming-problem.md)
- [Bellman operator on bounded continuous functions](bellman-operator-on-bounded-functions.md)

## Proof depends on

- [Infinite-horizon discounted dynamic programming problem](discounted-dynamic-programming-problem.md)
- [Bellman operator on bounded continuous functions](bellman-operator-on-bounded-functions.md)
- [Blackwell's sufficient conditions for a contraction](blackwell-sufficiency-conditions-for-contraction.md)
- [Berge's maximum theorem: upper hemicontinuity of the maximizers](../../../../Topology/ordered-topological-spaces/hemicontinuity-of-set-valued-maps/berge-maximum-upper-hemicontinuous-argma.md)

## Sources

- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76), Section 4.1 (Theorems 4.2–4.5) and Section 4.2 (Theorem 4.6, pp. 78–80).
- David Blackwell, "Discounted Dynamic Programming", *The Annals of Mathematical Statistics* 36(1):226–235, 1965, [doi:10.1214/aoms/1177700285](https://doi.org/10.1214/aoms/1177700285), Theorems 5–6 (pp. 232–233).
