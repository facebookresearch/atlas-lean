# Three-patch stream model invasion curve

This page concerns the resident equilibrium $(\boldsymbol u^*, \boldsymbol 0)$ of a two-species competition model on three stream patches. It asks for which random dispersal and drift rates $(d_2, q_2)$ of a rare mutant $\boldsymbol v$ this equilibrium resists invasion, in the sense of local stability.

**Model.** Two species with densities $\boldsymbol u = (u_1,u_2,u_3)$ and $\boldsymbol v = (v_1,v_2,v_3)$ live on three patches along a stream (patch $1$ upstream, patch $3$ downstream). They are identical except for their random dispersal rates $d_1, d_2 > 0$ and downstream drift rates $q_1, q_2 > 0$:

$$\begin{aligned}
u_1' &= -(d_1+q_1)u_1 + d_1u_2 + r_1u_1\left(1 - \tfrac{u_1+v_1}{k_1}\right),\\
u_2' &= (d_1+q_1)u_1 - (2d_1+q_1)u_2 + d_1u_3 + r_2u_2\left(1 - \tfrac{u_2+v_2}{k_2}\right),\\
u_3' &= (d_1+q_1)u_2 - d_1u_3 + r_3u_3\left(1 - \tfrac{u_3+v_3}{k_3}\right),
\end{aligned}$$

and the same equations for $\boldsymbol v$ with $(d_2, q_2)$, where $r_i > 0$ and the carrying capacities decrease downstream: $k_1 > k_2 > k_3 > 0$. Here $u_i$ and $v_i$ are the densities in patch $i$, and $r_i$ and $k_i$ are the growth rate and the carrying capacity in patch $i$ ($i = 1,2,3$). Each species alone has a unique globally stable positive equilibrium, giving semitrivial equilibria $(\boldsymbol u^*, \boldsymbol 0)$ and $(\boldsymbol 0, \boldsymbol v^*)$.

We write $\boldsymbol u^* = (u_1^*,u_2^*,u_3^*)$, so $u_i^*$ is the density of $\boldsymbol u$ in patch $i$ at the equilibrium where $\boldsymbol u$ lives alone, and $\sum_{i=1}^3$ is the sum over the three patches $i = 1,2,3$. The resident's rates $d_1, q_1$ are fixed and the mutant's rates $(d_2, q_2)$ vary over $d, q > 0$. The point $(d_2,q_2)$ lies above the curve when $q_2 > q^*_{\boldsymbol u}(d_2)$ and below it when $q_2 < q^*_{\boldsymbol u}(d_2)$. For a square matrix $A$, $s(A)$ is the largest real part of an eigenvalue of $A$. $D$ is the dispersal matrix with rows $(-1,1,0)$, $(1,-2,1)$ and $(0,1,-1)$, and $\operatorname{diag}(r_i(1 - u_i^*/k_i))$ is the diagonal matrix with diagonal entries $r_i(1 - u_i^*/k_i)$, $i = 1,2,3$.

**Theorem.** There are $d^* \in (0,\infty]$ and a continuous invasion curve $q = q^*_{\boldsymbol u}(d)$, $0 < d < d^*$, through $(d_1, q_1)$ such that $(\boldsymbol u^*, \boldsymbol 0)$ is locally stable when $d_2 < d^*$ and $(d_2,q_2)$ lies above the curve, or when $d_2 \ge d^*$, and unstable when $d_2 < d^*$ and $(d_2,q_2)$ lies below the curve. Here $d^* = \infty$ if $\sum_{i=1}^3 r_i(1 - u_i^*/k_i) \ge 0$; otherwise $d^*$ is the unique $d > 0$ with $s\big(dD + \operatorname{diag}(r_i(1 - u_i^*/k_i))\big) = 0$, where $s$ is the largest real part of an eigenvalue and $D$ is the dispersal matrix with rows $(-1,1,0)$, $(1,-2,1)$ and $(0,1,-1)$.

## Expansion

Stability of $(\boldsymbol u^*, \boldsymbol 0)$ is the sign of the principal eigenvalue $s\big(d_2 D + q_2 Q + \operatorname{diag}(r_i(1 - u_i^*/k_i))\big)$ of the linearization for the invader, where $D$ and $Q$ are the diffusion and drift matrices (the drift matrix $Q$ has rows $(-1,0,0)$, $(1,-1,0)$ and $(0,1,0)$). Writing $(d_2,q_2) = \mu(1, q_2/d_2)$ and using monotonicity of the principal eigenvalue in $\mu$ (for a fixed drift-to-diffusion ratio) yields the invasion curve.

## Sources

- Shanshan Chen, Jie Liu and Yixiang Wu, "On the impact of spatial heterogeneity and drift rate in a three-patch two-species Lotka–Volterra competition model over a stream", Zeitschrift für angewandte Mathematik und Physik 74 (2023), 117, <https://doi.org/10.1007/s00033-023-02009-6>; numbering as in arXiv:2301.06640: Theorem 3.1.
