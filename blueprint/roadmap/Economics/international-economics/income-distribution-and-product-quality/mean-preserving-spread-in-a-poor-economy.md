# A mean-preserving spread in a poor economy shifts variety toward high quality

**Definition used on this page.** For income distributions $G$ and $G'$ on $[0, \infty)$ with finite means, $G'$ is a *mean-preserving spread* of $G$ if $G' \ne G$, both have the same mean, and $\mathbb E_{G'}[\varphi] \ge \mathbb E_G[\varphi]$ for every convex $\varphi\colon\mathbb R \to \mathbb R$, with strict inequality for every strictly convex $\varphi$ (convex-order form).

**Setting.** Two qualities $0 < L < H$, a population $N > 0$ and break-even sales $z_L, z_H > 0$. For $s \in (0, 1)$ put $m_L = sN/z_L$, $m_H = (1 - s)N/z_H$, and

$$r(y; s) = \frac{m_L^{\theta_L}\phi_L(y)}{m_L^{\theta_L}\phi_L(y) + m_H^{\theta_H}\phi_H(y)},$$

the share of consumers with income $y$ who buy quality $L$ at the numbers $(m_L, m_H)$. As in the proof of the [unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md), the positive solution of the market-clearing system for distribution $G$ is $(m_L, m_H)$ at $s = t_G$, the unique zero of $h_G(s) = \mathbb E_G[r(y; s)] - s$, and $h_G > 0$ on $(0, t_G)$, $h_G < 0$ on $(t_G, 1)$. Call $G$ *poor at its solution* if $r(y; t_G) > 1/2$ for every $y$ in the support of $G$: a majority of every income class buys low quality.

**Theorem.**

1. *(Comparison.)* If $G'$ is a mean-preserving spread of $G$ and both $G$ and $G'$ are poor at their own solutions, then $t_{G'} < t_G$. So, at the solution for $G'$, $m_L$ is smaller and $m_H$ is larger than at the solution for $G$.
2. *(Autarky.)* In the setting of the autarky page ($z_q = x_q$), if $G'$ is a mean-preserving spread of $G$ and both economies are poor at their autarky equilibria, then the economy with $G'$ has more high-quality and fewer low-quality varieties.
3. *(Proposition 2(iii), derived.)* In the setting of the [trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md), suppose $N^R = N^P$, $G^R$ is a mean-preserving spread of $G^P$, each country is poor at its own effective numbers ($\rho^k_L(y) > \rho^k_H(y)$ for every income in the support of $G^k$), and the trade equilibrium with incomplete specialization exists. Then $R$ is a net exporter of the high-quality good and a net importer of the low-quality good.

**Proof.** (1) Write $r(y; s) = 1/(1 + \beta(s)\psi(y))$ with $\psi = \phi_H/\phi_L$, so $\psi(y) = e^{(H - L)y + \kappa}$ is a continuous increasing bijection of $\mathbb R$ onto $(0, \infty)$, and $\beta(s) = m_H^{\theta_H}/m_L^{\theta_L}$ is strictly decreasing in $s$. Hence $r(y; s) > 1/2$ exactly when $y < y^*(s) := \psi^{-1}(1/\beta(s))$, and $y^*$ is strictly increasing in $s$. By the [convexity of the high-quality share](convexity-of-the-high-quality-share.md), $r(\cdot; s) = 1 - \rho_H$ is strictly concave on $(-\infty, y^*(s))$.

Suppose, for contradiction, that $t_{G'} \ge t_G$, and write $t' = t_{G'}$. Then $y^*(t_G) \le y^*(t')$. The support of $G'$ is a closed subset of $[0, y^*(t'))$ and that of $G$ is a closed subset of $[0, y^*(t_G)) \subseteq [0, y^*(t'))$, so both lie in some interval $J = [0, b]$ with $b < y^*(t')$. On $J$, $-r(\cdot; t')$ is strictly convex and continuously differentiable. Extend it to a strictly convex function $\varphi$ on $\mathbb R$: for $y > b$ take the tangent line at $b$ plus $(y - b)^2$, and for $y < 0$ the tangent line at $0$ plus $y^2$. Then $\varphi = -r(\cdot; t')$ on both supports, so the definition gives $\mathbb E_{G'}[r(y; t')] < \mathbb E_G[r(y; t')]$. Hence $h_G(t') > h_{G'}(t') = 0$, so $t' < t_G$ by the sign pattern of $h_G$, contradicting $t' \ge t_G$. Therefore $t_{G'} < t_G$, and $m_L = sN/z_L$ falls while $m_H = (1 - s)N/z_H$ rises.

(2) Apply (1) with $z_q = x_q$.

(3) Each country's equations are the system above with $z_q = x_q/(1 + \lambda_q)$, the same for both countries, and the same $N$. By (1), $\tilde n^R_H > \tilde n^P_H$ and $\tilde n^R_L < \tilde n^P_L$. Net exports of $q$ from $R$ to $P$ have the sign of $\tilde n^R_q - \tilde n^P_q$, as in the proof of [richer country exports high quality in the two-quality trade equilibrium](richer-country-exports-high-quality.md) (part 3 of the trade-equilibrium theorem).

## Depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)
- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)

## Proof depends on

- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)
- [Convexity of the high-quality share in income](convexity-of-the-high-quality-share.md)
- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)
- [Richer country exports high quality in the two-quality trade equilibrium](richer-country-exports-high-quality.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section III, pp. 733–734 (if "a majority of every income class purchases low-quality products", a mean-preserving spread "causes the relative demand for high-quality goods to expand, inducing entry of producers of these varieties and exit of producers of low-quality products"), Appendix B.3, pp. 759–760, the discussion on p. 739, and Proposition 2(iii) on p. 740 ("if $N^R = N^P$, $\rho_L(y) > \rho_H(y)$ for all income groups in $R$ and $P$, and $G^R(\cdot)$ is a mean-preserving spread of $G^P(\cdot)$, then $R$ exports on net the high-quality goods and imports on net the low-quality goods"). **Derived, with disclosures:**
  - The mean-preserving spread is defined here in the convex-order form stated above, including the strictness clause.
  - Each distribution is assumed poor at its own solution, as in Proposition 2(iii), and the two solutions are compared discretely: the contradiction step evaluates concavity at the $G'$ solution, where it covers both supports.
  - "For all income groups" is read as every income in the support.
  - Part 3 assumes that the trade equilibrium exists (the source's "trade costs are sufficiently high").

  Read in the published version.
