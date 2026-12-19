# Euler equation and transversality condition for concave dynamic programs

For a strictly concave, strictly increasing, differentiable discounted dynamic program on a nonnegative orthant, an interior optimal path satisfies the Euler equation; conversely, the Euler equation together with the transversality condition is sufficient for global optimality.

Let $(X, \Gamma, F, \beta)$ satisfy the hypotheses of the [Bellman fixed-point](bellman-fixed-point-and-principle-of-optimality.md) and [concavity](concavity-and-monotonicity-of-the-value-function.md) theorems with $X \subseteq \mathbb{R}^\ell_+$ convex, $\beta \in (0, 1)$, convex graph $A$, and $F$ strictly concave, continuously differentiable on $\operatorname{int}(A)$, and strictly increasing in its first argument $x$ (so $D_1 F(x, y) \ge 0$ coordinatewise).

**Theorem (Stokey–Lucas–Prescott Theorems 4.11 and 4.15).**

1. **Necessity of the Euler equation:** If $\{x_t^*\}_{t=0}^{\infty} \in \Pi(x_0)$ is an optimal plan with $(x_t^*, x_{t+1}^*) \in \operatorname{int}(A)$ for every $t \ge 0$, then for every $t \ge 0$,

    $$
    D_2 F(x_t^*, x_{t+1}^*) + \beta D_1 F(x_{t+1}^*, x_{t+2}^*) = 0.
    $$

2. **Sufficiency with transversality (Theorem 4.15):** Conversely, if a feasible plan $\{x_t^*\}_{t=0}^{\infty} \in \Pi(x_0)$ satisfies $(x_t^*, x_{t+1}^*) \in \operatorname{int}(A)$ for all $t \ge 0$, the Euler equation above for all $t \ge 0$, and the transversality condition

    $$
    \lim_{t \to \infty} \beta^t D_1 F(x_t^*, x_{t+1}^*) \cdot x_t^* = 0,
    $$

    then $\{x_t^*\}$ attains $v^*(x_0)$ among all feasible plans in $\Pi(x_0)$.

**Proof sketch.** Part 1 combines the interior first-order condition $D_2 F(x_t^*, x_{t+1}^*) + \beta Dv(x_{t+1}^*) = 0$ with the Benveniste–Scheinkman envelope formula $Dv(x_{t+1}^*) = D_1 F(x_{t+1}^*, x_{t+2}^*)$. For part 2, concavity of $F$ gives for any rival plan $\{x_t\} \in \Pi(x_0)$:

$$
F(x_t^*, x_{t+1}^*) - F(x_t, x_{t+1}) \ge D_1 F \cdot (x_t^* - x_t) + D_2 F \cdot (x_{t+1}^* - x_{t+1}).
$$

Multiplying by $\beta^t$, summing over $t = 0, \dots, T$, and cancelling interior terms via the Euler equation leaves a terminal term bounded below by $-\beta^{T+1} D_1 F(x_{T+1}^*, x_{T+2}^*) \cdot x_{T+1}^*$ (using $D_1 F \ge 0$ and $x_{T+1} \ge 0$), which vanishes as $T \to \infty$ by the transversality condition.

## Depends on

- [Infinite-horizon discounted dynamic programming problem](discounted-dynamic-programming-problem.md)
- [Bellman fixed point and the principle of optimality](bellman-fixed-point-and-principle-of-optimality.md)
- [Concavity and monotonicity of the Bellman value function](concavity-and-monotonicity-of-the-value-function.md)
- [Benveniste–Scheinkman envelope theorem](benveniste-scheinkman-envelope-theorem.md)

## Proof depends on

- [Infinite-horizon discounted dynamic programming problem](discounted-dynamic-programming-problem.md)
- [Bellman fixed point and the principle of optimality](bellman-fixed-point-and-principle-of-optimality.md)
- [Concavity and monotonicity of the Bellman value function](concavity-and-monotonicity-of-the-value-function.md)
- [Benveniste–Scheinkman envelope theorem](benveniste-scheinkman-envelope-theorem.md)
- [Convexity via the tangent-plane inequality](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convex-on-iff-forall-le-add-fderiv-withi.md)

## Sources

- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76), Section 4.2 (Theorem 4.11, p. 86) and Section 4.5 (Theorem 4.15, p. 98).
