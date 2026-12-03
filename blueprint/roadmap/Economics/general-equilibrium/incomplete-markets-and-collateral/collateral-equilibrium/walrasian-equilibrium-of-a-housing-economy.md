# Walrasian equilibrium of a housing economy

Consider the durable goods economy of [Walrasian and GEI equilibrium with durable goods](walrasian-and-gei-equilibrium-with-durable-goods.md) with no uncertainty ($S = 1$) and two goods at each date: food $F$, which is perishable, and housing $H$, which is perfectly durable, so $F(1, x_0) = (0, x_{0H})$. Write bundles as $x = (x_{0F}, x_{0H}; x_{1F}, x_{1H})$. Fix $w \in (0, 18)$. There are two consumers:

- consumer 1 has endowment $e^1 = (18 - w, 1; 9, 0)$ and utility $u_1(x) = x_{0F} + x_{0H} + x_{1F} + x_{1H}$;
- consumer 2 has endowment $e^2 = (w, 0; 9, 0)$ and utility $u_2(x) = \log x_{0F} + 4x_{0H} + x_{1F} + 4x_{1H}$, with $\log 0 = -\infty$.

**Theorem.** The prices $\tilde p = (1, 8; 1, 4)$ and the bundles

$$\tilde x^1 = (17, 0; 18 - w, 0), \qquad \tilde x^2 = (1, 1; w, 1)$$

form a Walrasian equilibrium. The equilibrium utilities are $u_1(\tilde x^1) = 35 - w$ and $u_2(\tilde x^2) = 8 + w$.

**Proof.** *Budget sets.* Since $F(1, x_0) = (0, x_{0H})$ and $\tilde p_{1H} = 4$, the Walrasian budget constraint $\tilde p \cdot x \le \tilde p \cdot e + \tilde p \cdot (0, F(x_0))$ reads

$$x_{0F} + 4x_{0H} + x_{1F} + 4x_{1H} \le \tilde p \cdot e.$$

Write $\pi = (1, 4, 1, 4)$ for these effective prices. The endowment values are $\tilde p \cdot e^1 = 35 - w$ and $\tilde p \cdot e^2 = 9 + w$, and the bundles cost $\pi \cdot \tilde x^1 = 35 - w$ and $\pi \cdot \tilde x^2 = 9 + w$, so both are in their budget sets.

*Consumer 1.* The gradient of $u_1$ is $(1, 1, 1, 1) \le \pi$. For any $y \ge 0$ in the budget set, $u_1(y) \le \pi \cdot y \le 35 - w = u_1(\tilde x^1)$.

*Consumer 2.* The function $u_2$ is concave, and its gradient at $\tilde x^2$ is $(1/1, 4, 1, 4) = \pi$. For any $y \ge 0$ in the budget set with $y_{0F} > 0$, concavity gives

$$u_2(y) \le u_2(\tilde x^2) + \pi \cdot (y - \tilde x^2) \le u_2(\tilde x^2),$$

since $\pi \cdot y \le 9 + w = \pi \cdot \tilde x^2$. If $y_{0F} = 0$, then $u_2(y) = -\infty$.

*Markets.* $\tilde x^1 + \tilde x^2 = (18, 1; 18, 1)$, while $e^1 + e^2 = (18, 1; 18, 0)$ and the housing endowment leaves $(0, F(e^1_0 + e^2_0)) = (0, 0; 0, 1)$. So markets clear. ∎

The source states that this is the unique Walrasian equilibrium with $\tilde p_{0F} = 1$. This page states only that it is an equilibrium. Neither the price of housing nor date-0 consumption depends on $w$.

## Depends on

- [Walrasian and GEI equilibrium with durable goods](walrasian-and-gei-equilibrium-with-durable-goods.md)

## Proof depends on

None.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 5, Example 1, the economy and its Walrasian equilibrium, pp. 465–467.
