# Walrasian and GEI equilibrium with durable goods

Fix the commodities, spot prices and durable-goods technology $F$ of an [economy with collateralized securities](economy-with-collateralized-securities.md), and consumers $(e^i, u_i)$, $i = 1, \dots, I$.

*Walrasian equilibrium.* At commodity prices $p \in \mathbb{R}^{L(1+S)}_{++}$, the Walrasian budget set of a consumer with endowment $e$ is

$$B^W(e, p) = \bigl\{x \in \mathbb{R}^{L(1+S)}_+ : p \cdot x \le p \cdot e + p \cdot (0, F(x_0))\bigr\},$$

so a date-$0$ purchase conveys the right to what remains of it at date 1. A Walrasian equilibrium consists of prices $p$ and bundles $x^i \in B^W(e^i, p)$ such that:

- markets clear: $\sum_i x^i = \sum_i e^i + \sum_i (0, F(e^i_0))$;
- each $x^i$ maximizes $u_i$ over $B^W(e^i, p)$.

*GEI equilibrium.* A GEI security is a map $D : \{1, \dots, S\} \times \mathbb{R}^{L(1+S)}_{++} \to \mathbb{R}$, a claim to $D_s(p)$ units of account in state $s$. Given securities $D^1, \dots, D^J$, prices $p \in \mathbb{R}^{L(1+S)}_{++}$ and security prices $q \in \mathbb{R}^J$, the budget set of a consumer with endowment $e$ consists of the plans $(x, \varphi, \psi)$, with $x \in \mathbb{R}^{L(1+S)}_+$ and $\varphi, \psi \in \mathbb{R}^J_+$, such that

$$p_0 \cdot x_0 + q \cdot \varphi \le p_0 \cdot e_0 + q \cdot \psi,$$

$$p_s \cdot x_s + \sum_j \psi_j D^j_s(p) \le p_s \cdot e_s + p_s \cdot F_s(x_0) + \sum_j \varphi_j D^j_s(p) \quad (s = 1, \dots, S).$$

A GEI equilibrium consists of $p$, $q$ and plans in these budget sets such that:

- commodity markets clear as above, and security markets clear: $\sum_i \varphi^i = \sum_i \psi^i$;
- each plan maximizes $u_i$ over the consumer's budget set.

The GEI budget set has no collateral constraint, and its deliveries are the promises $D^j_s(p)$ themselves.

## Depends on

- [Economy with collateralized securities](economy-with-collateralized-securities.md)

## Proof depends on

None.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Sections 2.8 (WE with durable goods) and 2.9 (GEI with durable goods), pp. 452–453.
