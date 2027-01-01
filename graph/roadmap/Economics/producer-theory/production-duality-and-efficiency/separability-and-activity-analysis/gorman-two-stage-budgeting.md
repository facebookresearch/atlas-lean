# Gorman two-stage budgeting theorem

A consumer can first allocate income to groups using one price index per group and then spend within groups when preferences are weakly separable with homothetic group utilities, or strongly separable with group utilities of generalized Gorman polar form. Under regularity conditions Gorman shows that, apart from one exceptional case, only utilities that combine these two forms allow this.

**Setting.** Goods are partitioned into $G\ge 3$ groups, prices $p=(p_1,\dots,p_G)\in\mathbb{R}^n_{++}$, income $m>0$, and utility $u$ is continuous, strictly increasing and strictly quasiconcave with smooth demands. Weak separability means $u(x)=U(u_1(x_1),\dots,u_G(x_G))$ with $U$ strictly increasing in each argument. Perfect two-stage budgeting means there are scalar indexes $\pi_g(p_g)$ and allocation functions $m_g=M_g(\pi_1,\dots,\pi_G,m)$ such that the optimal $x_g$ equals the demand of $u_g$ at $(p_g,m_g)$ for all $(p,m)$.

**Theorem (Gorman 1959, §II).**

1. (Homothetic groups.) Suppose $u=U(u_1,\ldots,u_G)$ with $U$ strictly increasing in each coordinate and each group utility normalized to be positively linearly homogeneous, with positive unit cost $\pi_g(p_g)$. Then exact two-stage budgeting is possible: choose group quantities $z_g$ to maximize $U(z)$ subject to $\sum_g\pi_g(p_g)z_g\le m$, and allocate $m_g=\pi_g(p_g)z_g$ to group $g$. Within-group utility maximization recovers the original optimum.
2. (Strongly separable groups.) Suppose that, up to a strictly increasing transformation, $u=\sum_gu_g(x_g)$, and that the indirect utility of each group has generalized Gorman polar form, $v_g(p_g,m_g)=F_g\bigl(m_g/b_g(p_g)\bigr)+a_g(p_g)$ with $F_g$ strictly increasing, $b_g>0$ homogeneous of degree one and $a_g$ homogeneous of degree zero. Then exact two-stage budgeting is possible with the indexes $\pi_g=b_g$: choose $(m_g)$ to maximize $\sum_gF_g\bigl(m_g/b_g(p_g)\bigr)$ subject to $\sum_gm_g\le m$.

**Converse (Gorman 1959, Proposition II).** Let $G\ge3$, let all functions be smooth as in the source, and suppose that the number of groups with homothetic utility is not exactly $G-1$. Then exact two-stage budgeting is possible only if, up to a strictly increasing transformation, $u=\sum_{g\in D}u_g(x_g)+f\bigl((u_g(x_g))_{g\notin D}\bigr)$ for some set $D$ of groups, where the group utilities have the form in item 2 for $g\in D$ and are linearly homogeneous for $g\notin D$. Item 1 is the case that $D$ is empty, item 2 the case that $D$ contains all groups.

## Expansion

- Weak separability is necessary and sufficient for the second stage, for smooth preferences: within-group demands depend only on group prices and group expenditure.
- Sufficiency, first stage: in case (1) group expenditure functions factor through unit costs: a linearly homogeneous group utility has expenditure $\pi_g(p_g)z_g$ at level $z_g$, and since $U$ is strictly increasing one can optimize first over the achievable levels $z$ and then within groups. In case (2) one maximizes $\sum_gv_g(p_g,m_g)$ over the allocations $(m_g)$: the terms $a_g(p_g)$ do not depend on the allocation, so only the indexes $b_g(p_g)$ and $m$ enter.
- Necessity: if the indexes are smooth, the gradient of the expenditure of another group in $p_s$ is a scalar multiple of $\nabla\pi_s(p_s)$. For two prices of group $s$, where the effect of the second one is not zero, the ratio of the two effects is the ratio of the two partial derivatives of $\pi_s$, hence depends on $p_s$ only. With the first-order conditions of the first stage this forces the utility of each group into one of the two forms, using at least three groups.
- The converse needs regularity conditions on the scalar indexes: without them one real number can encode a whole finite price vector, so dependence on prices through scalar indexes alone restricts nothing.

## Depends on

- [Weak and strong separability](weak-separability.md)

## Proof depends on

- [Sono-Leontief separability theorem](sono-leontief-separability.md)
- [Hicks-Leontief composite commodity theorem](hicks-leontief-composite-commodity.md)

## Sources

- Gorman (1959), Separable utility and aggregation, Econometrica 27(3), 469-481: [doi:10.2307/1909472](https://doi.org/10.2307/1909472), Section II and Proposition II.
