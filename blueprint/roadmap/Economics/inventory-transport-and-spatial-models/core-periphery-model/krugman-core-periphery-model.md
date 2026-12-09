# Krugman's core–periphery model

Two regions $j = 1, 2$ have two sectors. Sector $A$ produces a homogeneous good with constant returns under perfect competition, using unskilled workers only, and its output is freely traded; it is the numeraire. Sector $M$ produces Dixit–Stiglitz differentiated varieties under increasing returns and monopolistic competition, using skilled workers only. Shipping $M$ goods across regions has iceberg cost $T > 1$. Each region has $L_U/2$ immobile unskilled workers; the $L$ skilled workers are mobile, with a share $\lambda$ in region $1$.

- **Preferences.** $U = C_A^{1-\mu}C_M^{\mu}$ with $C_M = \bigl[\int_0^{n^w}c(i)^{1-1/\sigma}di\bigr]^{1/(1-1/\sigma)}$, $0 < \mu < 1 < \sigma$, where $n^w$ is the mass of varieties.
- **Technology.** An $M$ firm producing $x$ has cost $w[F + rx]$ in skilled labor, with wage $w$. Units are normalized so that $r = 1 - 1/\sigma$, $F = \mu/\sigma$, one unit of unskilled labor produces one unit of $A$ (so the unskilled wage is $1$), and $L_U/L = (1 - \mu)/\mu$ with $L = \mu$.
- **Instantaneous equilibrium.** For given $\lambda$, all markets clear and trade is balanced. With mark-up pricing, free entry and full employment ($n^w = 1$), the incomes $Y_j$, price indices $G_j$ and skilled wages $w_j$ solve

    $$Y_1 = \mu\lambda w_1 + \tfrac{1-\mu}{2}, \qquad Y_2 = \mu(1 - \lambda)w_2 + \tfrac{1-\mu}{2},$$

    $$G_1^{1-\sigma} = \lambda w_1^{1-\sigma} + (1 - \lambda)(Tw_2)^{1-\sigma}, \qquad G_2^{1-\sigma} = \lambda(Tw_1)^{1-\sigma} + (1 - \lambda)w_2^{1-\sigma},$$

    $$w_1^{\sigma} = Y_1G_1^{\sigma-1} + T^{1-\sigma}Y_2G_2^{\sigma-1}, \qquad w_2^{\sigma} = T^{1-\sigma}Y_1G_1^{\sigma-1} + Y_2G_2^{\sigma-1}.$$

- **Long-run equilibrium.** The real skilled wage is $v_j = w_jG_j^{-\mu}$, and skilled workers migrate according to $\dot\lambda = \gamma\lambda(1 - \lambda)(v_1 - v_2)$ with $\gamma > 0$. A long-run equilibrium (steady state) is an instantaneous equilibrium with $\dot\lambda = 0$: either a core–periphery outcome $\lambda \in \{0, 1\}$ or an interior one with $v_1 = v_2$. $\mathcal L_0$ denotes the set of $\lambda \in [0, 1]$ at which an instantaneous equilibrium has $v_1 = v_2$.

## Expansion

Statement prerequisites:

No page: the statement is self-contained.

Proof prerequisites:

No page: a definition has no proof.

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 2.1 (the common structure and preferences (1)), Section 2.2 (the cost function (2)), Section 2.3 (normalizations), Section 2.4 (the instantaneous equilibrium system (11)) and Section 2.5 (real wages (12), the law of motion (14), long-run equilibria and the set (15)). (Read in the published version.)
