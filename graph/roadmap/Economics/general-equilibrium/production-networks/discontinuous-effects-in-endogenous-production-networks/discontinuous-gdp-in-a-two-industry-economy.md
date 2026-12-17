# Discontinuous GDP in a two-industry economy

Consider the [symmetric two-industry economy](quantities-in-a-symmetric-two-industry-economy.md) with $\mu_0 > 0$. Write $m = \log(1 + \mu_0)$, and let $\epsilon > 0$. Compare two technologies:

- (I) $a_1(\emptyset) = a_2(\emptyset) = \epsilon$ and $a_1(\{2\}) = a_2(\{1\}) = \frac{m}{2}$;
- (II) the same, except $a_1(\{2\}) = a_2(\{1\}) = \frac{m}{2} + \epsilon$.

**Theorem.**

1. Under (I), the unique equilibrium has network $(\emptyset, \emptyset)$, log prices $p_1 = p_2 = m - \epsilon$ and consumption levels $C^{I}_1 = C^{I}_2 = e^{\epsilon}/2$.
2. Under (II), the unique equilibrium has network $(\{2\}, \{1\})$, log prices $p_1 = p_2 = m - 2\epsilon$ and consumption levels

    $$C^{II}_1 = C^{II}_2 = \frac{(1 + 2\mu_0)\, e^{2\epsilon}}{2 (1 + \mu_0)}.$$

3. As $\epsilon \to 0^+$, $C^{I}_i \to \frac12$ while

    $$C^{II}_i \to \frac{1 + 2\mu_0}{2(1 + \mu_0)} = \frac12 + \frac{\mu_0}{2(1 + \mu_0)} > \frac12.$$

So an arbitrarily small change in technology changes consumption, and GDP, by an amount bounded away from zero.

**Proof.** By [equilibrium prices under Cobb–Douglas technologies](../endogenous-production-networks/equilibrium-prices-under-cobb-douglas-technologies.md), equilibrium log prices are the unique fixed point of

$$T_i(p) = m + \min\bigl(-a_i(\emptyset),\; -a_i(\{j\}) + \tfrac12 p_j\bigr) \qquad (\{i, j\} = \{1, 2\}),$$

and each industry's supplier set attains the minimum.

1. At $p_i = m - \epsilon$:

    $$-\frac{m}{2} + \frac{m - \epsilon}{2} = -\frac{\epsilon}{2} > -\epsilon.$$

    So $T_i(p) = m - \epsilon$, attained only by $\emptyset$. With $A_i(\emptyset) = e^\epsilon$, solving the symmetric two-industry equilibrium equations gives unique quantities and $C^{I}_i = e^\epsilon/2$.

2. At $p_i = m - 2\epsilon$:

    $$-\frac{m}{2} - \epsilon + \frac{m - 2\epsilon}{2} = -2\epsilon < -\epsilon.$$

    So $T_i(p) = m - 2\epsilon$, attained only by the other industry's good. With $P = e^{m - 2\epsilon} = (1 + \mu_0) e^{-2\epsilon}$, the equilibrium equations give $C^{II}_i = (1 + 2\mu_0)/(2P)$, which is the stated value.

3. This follows by letting $\epsilon \to 0^+$ in parts 1 and 2. ∎

The household's income includes rebates on sales to the other industry. When that industry becomes a customer, these rebates jump from zero, which is the source of the discontinuity.

## Remarks

The source prints $C^{II}_1 = C^{II}_2 = \frac{e^{2\epsilon}}{2}\,(1 + \mu_0)$ and the limit $\frac12 + \frac{\mu_0}{2}$ (Example 2, p. 49). The values in parts 2 and 3 differ: they evaluate the source's expression $C^{II}_i = \frac{e^{2\epsilon}}{2} + \mu_0 X_{12}$ at $X_{12} = 1/(2P)$ with $P = (1 + \mu_0)e^{-2\epsilon}$.

## Depends on

- [Symmetric two-industry economy](quantities-in-a-symmetric-two-industry-economy.md)

## Proof depends on

- [Equilibrium prices under Cobb–Douglas technologies](../endogenous-production-networks/equilibrium-prices-under-cobb-douglas-technologies.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 4.3, Example 2, pp. 48–49.
