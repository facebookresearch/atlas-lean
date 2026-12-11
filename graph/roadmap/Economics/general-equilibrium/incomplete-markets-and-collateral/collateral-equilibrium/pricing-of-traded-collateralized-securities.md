# Pricing of traded collateralized securities

Consider a collateral equilibrium of an [economy with collateralized securities](economy-with-collateralized-securities.md) in which every consumer's plan is financially interior, with the [fundamental, collateral and liquidity values](fundamental-collateral-and-liquidity-values.md) defined there. Let $(A^j, c^j)$ be a security that is traded in the equilibrium.

**Theorem.**

1. The price of $(A^j, c^j)$ equals its fundamental value to every consumer who buys it: $q_j = FV^i_{(A^j, c^j)}$ whenever $\varphi^i_j > 0$.
2. For every consumer $i$ who sells it ($\psi^i_j > 0$), the down payment of the leveraged purchase of $c^j$ equals the fundamental value of its residual:

    $$p_0 \cdot c^j - q_j = FV^i_{0c^j} - FV^i_{(A^j, c^j)}.$$

3. For such a seller, with a positive down payment, the net marginal utility per dollar of down payment equals the marginal utility of income at date 0:

    $$\mu^i_0 = \frac{MU^i_{0c^j} - MU^i_{(A^j, c^j)}}{p_0 \cdot c^j - q_j}.$$

## Depends on

- [Economy with collateralized securities](economy-with-collateralized-securities.md)
- [Fundamental, collateral and liquidity values](fundamental-collateral-and-liquidity-values.md)

## Proof depends on

None.

## Proof sketch

The source proves each part by a marginal perturbation of the optimal plan. For part 1, it changes the purchase $\varphi^i_j$. For parts 2 and 3, it changes the sale $\psi^i_j$ together with the collateral bundle $c^j$. In both cases the difference is funded from, or paid into, consumption of a date-0 good not held as collateral.

A proof must write out:

- that these perturbations are feasible in both directions, using $\varphi^i_j > 0$ or $\psi^i_j > 0$, the financial interiority, and how the state budgets absorb the change in deliveries;
- the one-sided directional derivatives of $u_i$ at $x^i$ along them, from continuous differentiability;
- the first-order condition that optimality imposes;
- the identification of the result with the marginal utilities of income in each spot, which also shows that $\mu^i_s$ does not depend on the commodity chosen.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 4, the Lemma before the proof of Theorem 2 and its proof, pp. 459–460.
