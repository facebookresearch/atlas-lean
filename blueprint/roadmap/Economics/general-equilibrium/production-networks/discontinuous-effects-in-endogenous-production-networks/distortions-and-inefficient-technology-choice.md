# Distortions and inefficient technology choice

Consider the two-industry economy of [quantities in a symmetric two-industry economy](quantities-in-a-symmetric-two-industry-economy.md) with:

- $\mu_0 > 0$;
- log productivities $a_1(\emptyset) = a_2(\emptyset) = 0$ and $a_1(\{2\}) = a_2(\{1\}) = 1$.

Write $m = \log(1 + \mu_0)$.

**Theorem.**

1. If $m < 2$, the economy has a unique equilibrium. Its network is $(\{2\}, \{1\})$, its log prices are $p_1 = p_2 = 2(m - 1)$, and its consumption levels are

    $$C_1 = C_2 = \frac{(1 + 2\mu_0)\, e^2}{2 (1 + \mu_0)^2} > \frac12.$$

2. If $m > 2$, the economy has a unique equilibrium. Its network is $(\emptyset, \emptyset)$, its log prices are $p_1 = p_2 = m$, and $C_1 = C_2 = \frac12$.

So when distortions rise past $\log(1 + \mu_0) = 2$, the equilibrium network loses its links, and the household's utility $\log C_1 + \log C_2$ falls.

**Proof.** By [equilibrium prices with restricted supplier sets](../endogenous-production-networks/equilibrium-prices-with-restricted-supplier-sets.md), equilibrium log prices are the unique fixed point of

$$T_1(p) = m + \min\bigl(0,\; -1 + \tfrac12 p_2\bigr), \qquad T_2(p) = m + \min\bigl(0,\; -1 + \tfrac12 p_1\bigr),$$

and each industry's supplier set attains the minimum.

1. At $p_1 = p_2 = 2(m-1)$, the second term is $-1 + (m - 1) = m - 2 < 0$. So $T_i(p) = 2m - 2 = p_i$, and the minimum is attained only by the other industry's good. Hence the log prices are $2(m - 1)$ and the network is $(\{2\}, \{1\})$.
2. At $p_1 = p_2 = m$, the second term is $-1 + m/2 > 0$. So $T_i(p) = m = p_i$, and the minimum is attained only by $\emptyset$. Hence the log prices are $m$ and the network is $(\emptyset, \emptyset)$.

Prices and networks are thus unique. By [quantities in a symmetric two-industry economy](quantities-in-a-symmetric-two-industry-economy.md), the quantities exist and are unique, so the equilibrium exists and is unique.

- In case 1, $P = e^{2(m-1)} = (1 + \mu_0)^2 / e^2$ and $C_i = (1 + 2\mu_0)/(2P)$. Since $m < 2$, $e^2 > (1 + \mu_0)^2$, so $C_i > (1 + 2\mu_0)/2 > \frac12$.
- In case 2, $A_i(\emptyset) = 1$ gives $C_i = \frac12$. ∎

This page computes the consumption levels from the equilibrium conditions, with the household's income including rebates on sales to both consumers and the other industry.

## Depends on

- [Quantities in a symmetric two-industry economy](quantities-in-a-symmetric-two-industry-economy.md)

## Proof depends on

- [Equilibrium prices with restricted supplier sets](../endogenous-production-networks/equilibrium-prices-with-restricted-supplier-sets.md)
- [Quantities in a symmetric two-industry economy](quantities-in-a-symmetric-two-industry-economy.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 3.3, Example 1, pp. 44–45.
