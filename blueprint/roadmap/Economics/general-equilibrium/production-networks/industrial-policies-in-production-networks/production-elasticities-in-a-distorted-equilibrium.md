# Production elasticities in a distorted equilibrium

In a [distorted equilibrium](distorted-equilibrium.md) with every $Q_i > 0$:

**Theorem.** For all sectors $i, j$,

$$\sigma_{ij} = (1 + \chi_{ij})\,\omega_{ij} = \frac{\partial\ln\mathcal C_i}{\partial\ln P_j}, \qquad \sigma^L_i = \omega^L_i.$$


**Proof.** Fix $i$, and let $(\ell^*, m^*)$ be the cost-minimizing plan for one unit, so that $z_iF_i(\ell^*, m^*) = 1$. The function $z_iF_i$ is concave and, by constant returns, exceeds $1$ at $2(\ell^*, m^*)$, so Slater's condition holds, and the Karush–Kuhn–Tucker conditions give a multiplier $\lambda \ge 0$ with

$$W \ge \lambda z_i\frac{\partial F_i}{\partial\ell} \text{ with equality if } \ell^* > 0, \qquad (1 + \chi_{ij})P_j \ge \lambda z_i\frac{\partial F_i}{\partial m_{ij}}, \text{ with equality if } m^*_{ij} > 0.$$

Multiply each condition by its input quantity and sum. With equality wherever the quantity is positive, Euler's identity for the degree-one function $F_i$ gives $\mathcal C_i = \lambda z_iF_i(\ell^*, m^*) = \lambda$. Hence $P_i = \lambda$.

- For $m^*_{ij} > 0$:

    $$\sigma_{ij} = m^*_{ij}\,\partial_{m_{ij}}F_i/F_i = m^*_{ij}(1 + \chi_{ij})P_j/(\lambda z_iF_i) = (1 + \chi_{ij})P_jm^*_{ij}/P_i.$$

    Since $M_{ij} = Q_im^*_{ij}$, this equals $(1 + \chi_{ij})\omega_{ij}$.

- For $m^*_{ij} = 0$: both sides vanish.
- The same computation gives $\sigma^L_i = \omega^L_i$ (both vanish if $\ell^* = 0$).

By the envelope theorem, $\partial\mathcal C_i/\partial P_j = (1 + \chi_{ij})m^*_{ij}$, so

$$\partial\ln\mathcal C_i/\partial\ln P_j = (1 + \chi_{ij})P_jm^*_{ij}/P_i = \sigma_{ij}.$$

 ∎

## Depends on

- [Distorted equilibrium](distorted-equilibrium.md)

## Proof depends on

None.

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section II.C, production elasticities and expenditure shares (p. 1893).
