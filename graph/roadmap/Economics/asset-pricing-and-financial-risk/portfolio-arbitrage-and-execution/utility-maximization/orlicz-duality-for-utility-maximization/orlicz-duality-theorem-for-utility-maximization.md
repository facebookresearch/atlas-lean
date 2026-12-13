# Orlicz duality theorem for utility maximization

In the [Orlicz space setting for utility maximization](orlicz-space-setting-for-utility-maximization.md), suppose some $W \in L^{\hat u}_+$ satisfies $\sup_{k \in \mathcal K^W} E[u(x + k)] < u(+\infty)$ for some $x > a$. Then $\mathcal M^W \ne \emptyset$ and

$$U^W(x) = \sup_{f \in \mathcal C^W} E[u(x + f)] = \min_{\lambda > 0,\ Q \in \mathcal M^W}\Big(\lambda(x + \|Q_s\|) + E\Big[\Phi\Big(\lambda\frac{dQ_r}{dP}\Big)\Big]\Big),$$

where $Q = Q_r + Q_s$ is the decomposition into regular and singular parts.

## Depends on

- [Orlicz space setting for utility maximization](orlicz-space-setting-for-utility-maximization.md)

## Proof depends on

- [Truncated terminal gains give the same utility value](truncation-does-not-change-the-utility-value.md)

## Proof route

The first equality is the truncation result. The concave functional $f \mapsto E[u(f)]$ on $L^{\hat u}$ is proper and norm continuous at some point of $\mathcal C^W$, and its concave conjugate is $z \mapsto -E[\Phi(dz_r/dP)] - \|z_s\|$, by a representation of convex integral functionals on Orlicz spaces with singular parts. Fenchel duality then gives the minimum over the polar $(\mathcal C^W)^0$, and the bound $U^W(x) < u(+\infty)$ forces optimal dual elements to have nonzero regular part, which allows the reparametrization through $\lambda$ and $\mathcal M^W$; a translation handles general $x$.

## Sources

- S. Biagini and M. Frittelli, "A unified framework for utility maximization problems: an Orlicz space approach", *The Annals of Applied Probability* 18(3):929–966, 2008, <https://doi.org/10.1214/07-AAP469>, read from the IMS electronic reprint arXiv:0806.2582v1, which differs from the original only in pagination and typographic detail: Section 3.2, Theorem 21 and its proof, with Proposition 16.
