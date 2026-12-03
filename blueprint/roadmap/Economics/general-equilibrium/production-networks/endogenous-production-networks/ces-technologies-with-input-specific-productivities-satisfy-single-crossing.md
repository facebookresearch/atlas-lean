# CES technologies with input-specific productivities satisfy single crossing

In an [economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md), let industry $i$ have a CES technology with input-specific productivities:

$$F_i(S_i, L_i, X_i) = \Bigl(\sum_{j \in S_i} \alpha_{ij} (A_{ij} X_{ij})^{\frac{\sigma - 1}{\sigma}} + \Bigl(1 - \sum_{j \in S_i} \alpha_{ij}\Bigr) L_i^{\frac{\sigma - 1}{\sigma}}\Bigr)^{\frac{\sigma}{\sigma - 1}},$$

with $\sigma > 0$, $\sigma \ne 1$, productivities $A_{ij} > 0$, and weights $\alpha_{ij} > 0$ with $\sum_{j \in N} \alpha_{ij} < 1$. Each input $j$ keeps its productivity $A_{ij}$ whatever other inputs are used.

**Theorem.** Industry $i$'s unit cost satisfies the [technology-price single-crossing condition](technology-price-single-crossing-condition.md).

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)
- [Technology-price single-crossing condition](technology-price-single-crossing-condition.md)

## Proof depends on

None.

## Proof sketch

A proof must:

- compute the unit cost of this technology for each supplier set, including how the labor weight $1 - \sum_{j \in S_i} \alpha_{ij}$ changes with $S_i$, for both $\sigma < 1$ and $\sigma > 1$;
- show that the sign of $K_i(S'_i, P) - K_i(S_i, P)$ for $S_i \subseteq S'_i$ is preserved when the prices of goods other than $i$ fall;
- treat supplier sets that contain the industry's own good $i$, since the condition does not restrict the own price $P'_i$.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 4.2, Proposition 3 and equation (11), pp. 47–48, whose proof the source gives in its Supplemental Material.
