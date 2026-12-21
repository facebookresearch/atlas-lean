# Global competition outcome in the three-patch Lotka–Volterra stream model

**Model.** Two species with densities $\boldsymbol u = (u_1,u_2,u_3)$ and $\boldsymbol v = (v_1,v_2,v_3)$ live on three patches along a stream (patch $1$ upstream, patch $3$ downstream). They are identical except for their random dispersal rates $d_1, d_2 > 0$ and downstream drift rates $q_1, q_2 > 0$:

$$\begin{aligned}
u_1' &= -(d_1+q_1)u_1 + d_1u_2 + r_1u_1\left(1 - \tfrac{u_1+v_1}{k_1}\right),\\
u_2' &= (d_1+q_1)u_1 - (2d_1+q_1)u_2 + d_1u_3 + r_2u_2\left(1 - \tfrac{u_2+v_2}{k_2}\right),\\
u_3' &= (d_1+q_1)u_2 - d_1u_3 + r_3u_3\left(1 - \tfrac{u_3+v_3}{k_3}\right),
\end{aligned}$$

and the same equations for $\boldsymbol v$ with $(d_2, q_2)$, where $r_i > 0$ and the carrying capacities decrease downstream: $k_1 > k_2 > k_3 > 0$. In the single- and two-species systems, nonnegative initial data admit nonnegative solutions on $[0,\infty)$; stability means Lyapunov stability among these solutions, and global stability also requires convergence whenever each species in the system is initially present on at least one patch. Each species alone has a unique globally stable positive equilibrium, giving semitrivial equilibria $(\boldsymbol u^*, \boldsymbol 0)$ and $(\boldsymbol 0, \boldsymbol v^*)$.

**Theorem.** Define

$$G_{11} = \left\{(d,q) : d \ge d_1,\ q \ge \tfrac{q_1}{d_1}d\right\}\setminus\{(d_1,q_1)\}, \qquad G_{21} = \left\{(d,q) : 0 < d \le d_1,\ 0 < q \le \tfrac{q_1}{d_1}d\right\}\setminus\{(d_1,q_1)\}.$$

1. If $(d_2, q_2) \in G_{11}$ (neither the dispersal rate nor the drift-to-dispersal ratio is smaller for $\boldsymbol v$, and at least one is larger), then $(\boldsymbol u^*, \boldsymbol 0)$ is globally asymptotically stable: $\boldsymbol u$ wins.
2. If $(d_2, q_2) \in G_{21}$, then $(\boldsymbol 0, \boldsymbol v^*)$ is globally asymptotically stable: $\boldsymbol v$ wins.

Moreover there are $d^* \in (0,\infty]$ and a continuous invasion curve $q = q^*_{\boldsymbol u}(d) > 0$, $0 < d < d^*$, through $(d_1, q_1)$ such that $(\boldsymbol u^*, \boldsymbol 0)$ is locally stable when $d_2 < d^*$ and $(d_2,q_2)$ lies above the curve, or when $d_2 \ge d^*$, and unstable when $d_2 < d^*$ and $(d_2,q_2)$ lies below the curve. Here $d^* = \infty$ if $\sum_{i=1}^3 r_i(1 - u_i^*/k_i) \ge 0$; otherwise $d^*$ is the unique $d > 0$ with $s\big(dD + \operatorname{diag}(r_i(1 - u_i^*/k_i))\big) = 0$, where $s$ is the largest real part of an eigenvalue and $D$ is the dispersal matrix with rows $(-1,1,0)$, $(1,-2,1)$ and $(0,1,-1)$.

## Remarks

The source's claims beyond the statement above.

Because favorable habitat is upstream, faster drift is costly: a mutant that disperses at least as fast and drifts at least proportionally more than the resident ($(d_2, q_2) \in G_{11}$) cannot invade (Corollary 3.12(i)). The drift-to-diffusion ratio alone does not decide invasion, however: when $q_1 < \min\{r_1(k_1-k_2)/k_1,\ r_3(k_2-k_3)/k_3\}$, a slower-dispersing mutant with a higher drift-to-diffusion ratio and no larger drift ($0 < d_2 \le d_1$, $\tfrac{q_1}{d_1}d_2 < q_2 \le q_1$, the source's region $G_{23}$) invades and wins (Theorem 3.6(i)).

## Sources

- Shanshan Chen, Jie Liu and Yixiang Wu, "On the impact of spatial heterogeneity and drift rate in a three-patch two-species Lotka–Volterra competition model over a stream", Zeitschrift für angewandte Mathematik und Physik 74 (2023), 117, <https://doi.org/10.1007/s00033-023-02009-6>; numbering as in arXiv:2301.06640: Theorem 3.1 and Corollary 3.12.
