# Latitude of an equilibrium

The latitude is a resilience measure of a stable equilibrium of a planar system. It quantifies the size of the equilibrium's basin of attraction inside a bounded region of interest, as a measure of robustness to random state perturbations.

Let $X'=F(X)$, $X\in\mathbb R^2$, with $F\in C^1$, have an asymptotically stable equilibrium $P$ with basin of attraction $\mathcal A(P)$, the set of initial states whose trajectories converge to $P$. Fix a bounded region of interest $C$ of positive area containing the relevant attractors. $\operatorname{Area}$ denotes the area (planar Lebesgue measure) of a set.

**Definition.** The **latitude** (size of the basin) of $P$ is $L(P)=\frac{\operatorname{Area}\bigl(\mathcal A(P)\cap C\bigr)}{\operatorname{Area}(C)}\in[0,1]$. Basins of distinct equilibria are disjoint, so if $Q$ is another asymptotically stable equilibrium and every point of $C$ outside a set of zero area lies in $\mathcal A(P)\cup\mathcal A(Q)$, then $L(P)+L(Q)=1$. A globally stable equilibrium, whose basin contains $C$, has latitude $1$.

This is the case the source uses. In the bistable parameter region of its tumour model, with stable tumour-free equilibrium $P_0$, stable cancer equilibrium $P_2$, and $C$ the smallest box containing $P_0$ and $P_2$, it states $L(P_0)+L(P_2)=1$.

**Computing the latitude.** When $\partial\mathcal A(P)\cap C$ (the part of the boundary of the basin inside $C$) is made of the stable separatrix (stable invariant curve) $S$ of a saddle $X^*$ and segments $L_i$ of $\partial C$, Green's theorem gives

$$\operatorname{Area}\bigl(\mathcal A(P)\cap C\bigr)=\oint_{\partial(\mathcal A(P)\cap C)}x_1\,dx_2=\int_Sx_1\,dx_2+\sum_i\int_{L_i}x_1\,dx_2,$$

where $X=(x_1,x_2)$ and $S$ is approximated by a power series. Diagonalize $J=F'(X^*)=M\operatorname{diag}(k_{11},k_{22})M^{-1}$ with $k_{11}<0<k_{22}$, set $U=M^{-1}(X-X^*)=(u,v)$, and write the stable invariant curve as $v=p(u)=c_2u^2+c_3u^3+\cdots$. Then determine the $c_j$ recursively from the invariance equation $p'(u)f(u,p(u))=g(u,p(u))$, where $(f,g)$ is the vector field in $U$ coordinates.

## Expansion

Latitude measures robustness to random state perturbations: a large basin is hard to leave by chance.

## Depends on

None.

## Proof depends on

- [Green's theorem](../../../../../Analysis/real-functions/multivariable-calculus/greens-theorem.md)

## Sources

- A. C. Fassoni and H. M. Yang, *An ecological resilience perspective on cancer: insights from a toy model*, arXiv:1604.08921 (2016), Section 5.1. <https://doi.org/10.48550/arXiv.1604.08921>
