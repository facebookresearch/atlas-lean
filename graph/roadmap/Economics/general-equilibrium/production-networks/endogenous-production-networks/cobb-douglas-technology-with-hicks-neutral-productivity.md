# Cobb–Douglas technology with Hicks-neutral productivity

In an [economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md), industry $i$ has a *Cobb–Douglas technology with Hicks-neutral productivity* when it is described by:

- exponents $\alpha_{ij} > 0$ for $j \in N$ with $\sum_{j \in N} \alpha_{ij} < 1$;
- a scalar productivity $A_i(S_i) > 0$ for every supplier set $S_i \subseteq N$.

For a supplier set $S_i$, write $\sigma_i(S_i) = \sum_{j \in S_i} \alpha_{ij}$. The production function is

$$F_i\bigl(S_i, A_i(S_i), L_i, X_i\bigr) = \frac{A_i(S_i)\, L_i^{\,1 - \sigma_i(S_i)} \prod_{j \in S_i} X_{ij}^{\alpha_{ij}}}{\bigl(1 - \sigma_i(S_i)\bigr)^{1 - \sigma_i(S_i)} \prod_{j \in S_i} \alpha_{ij}^{\alpha_{ij}}}$$

for $L_i \ge 0$ and $X_{ij} \ge 0$ ($j \in S_i$), with the empty product equal to $1$. In particular, $F_i(\emptyset, A_i(\emptyset), L_i, X_i) = A_i(\emptyset) L_i$.

The exponents sum to $1$, so $F_i$ has constant returns to scale in $(L_i, X_i)$. The labor exponent $1 - \sigma_i(S_i)$ is positive for every $S_i$, so labor is essential: $F_i = 0$ when $L_i = 0$. The denominator is a normalization: it does not depend on inputs, and it makes the unit cost take the simple form of the [unit cost of a Cobb–Douglas technology](unit-cost-of-a-cobb-douglas-technology.md).

This page requires $\sum_{j \in N} \alpha_{ij} < 1$, which is what keeps the labor exponent positive for every supplier set.

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 2.4, the Cobb–Douglas family with Hicks-neutral technology and its footnote 15 on the normalization, pp. 41–42.
