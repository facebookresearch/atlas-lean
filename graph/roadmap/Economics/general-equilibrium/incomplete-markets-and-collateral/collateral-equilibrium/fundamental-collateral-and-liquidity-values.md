# Fundamental, collateral and liquidity values

Consider an [economy with collateralized securities](economy-with-collateralized-securities.md) and a collateral equilibrium with prices $p, q$ and plans $(x^i, \varphi^i, \psi^i)$. Suppose consumer $i$'s plan is *financially interior*:

- $x^i_s > 0$ for every spot $s$;
- $x^i_0 > \operatorname{Coll}(\psi^i)$;
- $u_i$ is continuously differentiable at $x^i$.

The values below use these quantities:

- *Marginal utilities.* For $s \ge 1$, $MU^i_{sk} = \partial u_i(x^i)/\partial x_{sk}$, and the marginal utility of income in state $s$ is $\mu^i_s = MU^i_{s\ell}/p_{s\ell}$ for any $\ell$ with $x^i_{s\ell} > 0$. For date-$0$ goods,

    $$MU^i_{0k} = \frac{\partial u_i(x^i)}{\partial x_{0k}} + \sum_{s=1}^S \mu^i_s\, p_s \cdot F_s(\delta_{0k}).$$

    The marginal utility of income at date 0 is $\mu^i_0 = MU^i_{0\ell}/p_{0\ell}$ for any $\ell$ with $x^i_{0\ell} > \operatorname{Coll}(\psi^i)_\ell$. For a bundle $y \in \mathbb{R}^L_+$, $MU^i_{0y} = \sum_k MU^i_{0k}\, y_k$.

- *Marginal utility of a security* $(A, c)$, from its deliveries: $MU^i_{(A,c)} = \sum_{s=1}^S \mu^i_s \operatorname{Del}((A, c), s, p)$.

The values to consumer $i$ are:

- the *fundamental values* $FV^i_{(A,c)} = MU^i_{(A,c)}/\mu^i_0$, $FV^i_{0k} = MU^i_{0k}/\mu^i_0$ and $FV^i_{0y} = MU^i_{0y}/\mu^i_0$;
- the *collateral values* $CV^i_{0k} = p_{0k} - FV^i_{0k}$ and $CV^i_{0y} = p_0 \cdot y - FV^i_{0y}$;
- the *liquidity value* $LV^i_{(A,c)} = q_{(A,c)} - FV^i_{(A,c)}$.

A *leveraged purchase* of the bundle $c$ through the sale of $(A, c)$ has price $p_0 \cdot c - q_{(A,c)}$, the down payment, and fundamental value $FV^i_{0c} - FV^i_{(A,c)}$.

The source states that the definitions of $\mu^i_s$ and $\mu^i_0$ do not depend on the commodity $\ell$ chosen. This follows from the consumer's first-order conditions at an optimum.

## Depends on

- [Economy with collateralized securities](economy-with-collateralized-securities.md)

## Proof depends on

None.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 4, the maintained assumptions (a)–(c) and the definitions of marginal utilities and of fundamental, collateral and liquidity values, after Fostel and Geanakoplos (2008), pp. 456–459.
