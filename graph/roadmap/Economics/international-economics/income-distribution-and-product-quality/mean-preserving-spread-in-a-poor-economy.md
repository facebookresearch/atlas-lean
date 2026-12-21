# A mean-preserving spread in a poor economy shifts variety toward high quality

**Definition used on this page.** For income distributions $G$ and $G'$ on $[0, \infty)$ with finite means, $G'$ is a *mean-preserving spread* of $G$ if $G' \ne G$, both have the same mean, and $\mathbb E_{G'}[\varphi] \ge \mathbb E_G[\varphi]$ for every convex $\varphi\colon\mathbb R \to \mathbb R$, with strict inequality for every strictly convex $\varphi$ (convex-order form).

**Setting.** Two qualities $0 < L < H$, a population $N > 0$ and break-even sales $z_L, z_H > 0$. For $s \in (0, 1)$ put $m_L = sN/z_L$, $m_H = (1 - s)N/z_H$, and

$$r(y; s) = \frac{m_L^{\theta_L}\phi_L(y)}{m_L^{\theta_L}\phi_L(y) + m_H^{\theta_H}\phi_H(y)},$$

the share of consumers with income $y$ who buy quality $L$ at the numbers $(m_L, m_H)$. As in the proof of the [unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md), the positive solution of the market-clearing system for distribution $G$ is $(m_L, m_H)$ at $s = t_G$, the unique zero of $h_G(s) = \mathbb E_G[r(y; s)] - s$, and $h_G > 0$ on $(0, t_G)$, $h_G < 0$ on $(t_G, 1)$. Call $G$ *poor at its solution* if $r(y; t_G) > 1/2$ for every $y$ in the support of $G$: a majority of every income class buys low quality.

**Theorem.**

1. *(Autarky.)* In the setting of the autarky page ($z_q = x_q$), if $G'$ is a mean-preserving spread of $G$ and both economies are poor at their autarky equilibria, then the economy with $G'$ has more high-quality and fewer low-quality varieties.
2. *(Proposition 2(iii).)* In the setting of the [trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md), suppose $N^R = N^P$, $G^R$ is a mean-preserving spread of $G^P$, each country is poor at its own effective numbers ($\rho^k_L(y) > \rho^k_H(y)$ for every income in the support of $G^k$), and the trade equilibrium with incomplete specialization exists. Then $R$ is a net exporter of the high-quality good and a net importer of the low-quality good.


## Depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)
- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)
- [Convexity of the high-quality share in income](convexity-of-the-high-quality-share.md)
- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)
- [Richer country exports high quality in the two-quality trade equilibrium](richer-country-exports-high-quality.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section III, pp. 733–734 (if "a majority of every income class purchases low-quality products", a mean-preserving spread "causes the relative demand for high-quality goods to expand, inducing entry of producers of these varieties and exit of producers of low-quality products"), Appendix B.3, pp. 759–760, the discussion on p. 739, and Proposition 2(iii) on p. 740 ("if $N^R = N^P$, $\rho_L(y) > \rho_H(y)$ for all income groups in $R$ and $P$, and $G^R(\cdot)$ is a mean-preserving spread of $G^P(\cdot)$, then $R$ exports on net the high-quality goods and imports on net the low-quality goods"). **The page assumes:**
  - The mean-preserving spread is defined here in the convex-order form stated above, including the strictness clause.
  - Each distribution is poor at its own solution, as in Proposition 2(iii).
  - "For all income groups" is read as every income in the support.
  - Part 2 assumes that the trade equilibrium exists (the source's "trade costs are sufficiently high").

  Read in the published version.
