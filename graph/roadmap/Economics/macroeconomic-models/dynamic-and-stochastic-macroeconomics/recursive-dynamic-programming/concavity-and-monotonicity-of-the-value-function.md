# Concavity and monotonicity of the Bellman value function

In a discounted dynamic programming problem with convex feasible graph and strictly concave period return, the unique Bellman fixed point is strictly concave, inherits monotonicity from the return and correspondence, and yields a unique continuous policy function.

Let $(X, \Gamma, F, \beta)$ satisfy the hypotheses of the [Bellman fixed-point theorem](bellman-fixed-point-and-principle-of-optimality.md) with $X \subseteq \mathbb{R}^\ell$ convex, [Bellman operator](bellman-operator-on-bounded-functions.md) $T$, unique value function $v \in C_b(X)$, and optimal policy correspondence $G$.

**Theorem (Stokey–Lucas–Prescott Theorems 4.7–4.8).**

1. **Strict monotonicity (Theorem 4.7):** If $F(\cdot, y)$ is strictly increasing in the coordinatewise order for each $y \in X$ and $x \le x'$ implies $\Gamma(x) \subseteq \Gamma(x')$, then $v$ is strictly increasing on $X$.
2. **Strict concavity and single-valued policy (Theorem 4.8):** If the graph $A$ of $\Gamma$ is convex and $F$ is strictly concave in the sense that for all $(x, y), (x', y') \in A$ with $x \neq x'$ and $\theta \in (0, 1)$,

    $$
    F\bigl(\theta x + (1 - \theta)x', \theta y + (1 - \theta)y'\bigr) > \theta F(x, y) + (1 - \theta) F(x', y'),
    $$

    then $v$ is strictly concave on $X$, and $G(x) = \{g(x)\}$ is a singleton for every $x \in X$, defining a continuous optimal policy function $g : X \to X$.

**Proof sketch.** The closed subsets of $C_b(X)$ consisting of nondecreasing functions and of concave functions are each mapped into themselves by the contraction $T$, so their unique fixed point $v$ is nondecreasing and concave; one further application of $T$ to $v$ upgrades both properties to strict monotonicity and strict concavity. Strict concavity of $y \mapsto F(x, y) + \beta v(y)$ on the convex set $\Gamma(x)$ forces a unique maximizer $g(x)$, and a single-valued upper hemicontinuous compact-valued correspondence is continuous.

## Depends on

- [Infinite-horizon discounted dynamic programming problem](discounted-dynamic-programming-problem.md)
- [Bellman operator on bounded continuous functions](bellman-operator-on-bounded-functions.md)
- [Bellman fixed point and the principle of optimality](bellman-fixed-point-and-principle-of-optimality.md)

## Proof depends on

- [Infinite-horizon discounted dynamic programming problem](discounted-dynamic-programming-problem.md)
- [Bellman operator on bounded continuous functions](bellman-operator-on-bounded-functions.md)
- [Bellman fixed point and the principle of optimality](bellman-fixed-point-and-principle-of-optimality.md)

## Sources

- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76), Section 4.2, Theorems 4.7 and 4.8 (pp. 80–82).
