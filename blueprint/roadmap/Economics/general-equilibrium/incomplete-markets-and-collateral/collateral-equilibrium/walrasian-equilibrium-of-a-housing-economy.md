# Walrasian equilibrium of a housing economy

Consider the durable goods economy of [Walrasian and GEI equilibrium with durable goods](walrasian-and-gei-equilibrium-with-durable-goods.md) with no uncertainty ($S = 1$) and two goods at each date: food $F$, which is perishable, and housing $H$, which is perfectly durable, so $F(1, x_0) = (0, x_{0H})$. Write bundles as $x = (x_{0F}, x_{0H}; x_{1F}, x_{1H})$. Fix $w \in (0, 18)$. There are two consumers:

- consumer 1 has endowment $e^1 = (18 - w, 1; 9, 0)$ and utility $u_1(x) = x_{0F} + x_{0H} + x_{1F} + x_{1H}$;
- consumer 2 has endowment $e^2 = (w, 0; 9, 0)$ and utility $u_2(x) = \log x_{0F} + 4x_{0H} + x_{1F} + 4x_{1H}$, with $\log 0 = -\infty$.

**Theorem.** The prices $\tilde p = (1, 8; 1, 4)$ and the bundles

$$\tilde x^1 = (17, 0; 18 - w, 0), \qquad \tilde x^2 = (1, 1; w, 1)$$

form the unique Walrasian equilibrium with $\tilde p_{0F} = 1$. The equilibrium utilities are $u_1(\tilde x^1) = 35 - w$ and $u_2(\tilde x^2) = 8 + w$.

Neither the price of housing nor date-0 consumption depends on $w$.

## Depends on

- [Walrasian and GEI equilibrium with durable goods](walrasian-and-gei-equilibrium-with-durable-goods.md)

## Proof depends on

None.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 5, Example 1, the economy and its Walrasian equilibrium, pp. 465–467.
