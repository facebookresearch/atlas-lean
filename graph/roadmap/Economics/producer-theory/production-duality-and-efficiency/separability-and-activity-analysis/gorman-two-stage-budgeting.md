# Gorman two-stage budgeting theorem

A consumer can first allocate income to groups using one price index per group and then spend within groups exactly when preferences are weakly separable with homothetic group utilities, or strongly separable with group utilities of generalized Gorman polar form.

**Setting.** Goods are partitioned into $G\ge 3$ groups, prices $p=(p_1,\dots,p_G)\in\mathbb{R}^n_{++}$, income $m>0$, and utility $u$ is continuous, strictly increasing and strictly quasiconcave with smooth demands. Weak separability means $u(x)=U(u_1(x_1),\dots,u_G(x_G))$. Perfect two-stage budgeting means there are scalar indexes $\pi_g(p_g)$ and allocation functions $m_g=M_g(\pi_1,\dots,\pi_G,m)$ such that the optimal $x_g$ equals the demand of $u_g$ at $(p_g,m_g)$ for all $(p,m)$.

**Theorem (homothetic-group case of Gorman 1959, §II).** Suppose $u=U(u_1,\ldots,u_G)$ with $U$ strictly increasing in each coordinate and each group utility normalized to be positively linearly homogeneous, with positive unit cost $\pi_g(p_g)$. Then exact two-stage budgeting is possible: choose group quantities $z_g$ to maximize $U(z)$ subject to $\sum_g\pi_g(p_g)z_g\le m$, and allocate $m_g=\pi_g(p_g)z_g$ to group $g$. Within-group utility maximization recovers the original optimum.

## Expansion

- Weak separability is necessary and sufficient for the second stage: within-group demands depend only on group prices and group expenditure.
- Sufficiency: in case (1) group expenditure functions factor through unit costs; in case (2) the additive structure lets $a_g$ and $b_g$ aggregate into the first stage.
- Necessity: requiring first-stage allocations to depend on prices only through scalar indexes for all prices forces the group expenditure functions into one of the two forms, using at least three groups.

## Depends on

- [Weak and strong separability](weak-separability.md)

## Proof depends on

- [Sono-Leontief separability theorem](sono-leontief-separability.md)
- [Hicks-Leontief composite commodity theorem](hicks-leontief-composite-commodity.md)

## Sources

- Gorman (1959), Separable utility and aggregation, Econometrica 27(3), 469-481: [doi:10.2307/1909472](https://doi.org/10.2307/1909472)
