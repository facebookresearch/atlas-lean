# Three-patch stream model: resident wins on G11

This page concerns a resident species $\boldsymbol u$ and a mutant species $\boldsymbol v$ that compete on three patches of a stream where the upstream habitat is better. It asks which species wins globally when the mutant disperses at least as fast as the resident and drifts at least proportionally more.

**Model.** Two species with densities $\boldsymbol u = (u_1,u_2,u_3)$ and $\boldsymbol v = (v_1,v_2,v_3)$ live on three patches along a stream (patch $1$ upstream, patch $3$ downstream). They are identical except for their random dispersal rates $d_1, d_2 > 0$ and downstream drift rates $q_1, q_2 > 0$:

$$\begin{aligned}
u_1' &= -(d_1+q_1)u_1 + d_1u_2 + r_1u_1\left(1 - \tfrac{u_1+v_1}{k_1}\right),\\
u_2' &= (d_1+q_1)u_1 - (2d_1+q_1)u_2 + d_1u_3 + r_2u_2\left(1 - \tfrac{u_2+v_2}{k_2}\right),\\
u_3' &= (d_1+q_1)u_2 - d_1u_3 + r_3u_3\left(1 - \tfrac{u_3+v_3}{k_3}\right),
\end{aligned}$$

and the same equations for $\boldsymbol v$ with $(d_2, q_2)$, where $r_i > 0$ and the carrying capacities decrease downstream: $k_1 > k_2 > k_3 > 0$. Here $u_i$ and $v_i$ are the densities in patch $i$, and $r_i$ and $k_i$ are the growth rate and the carrying capacity in patch $i$ ($i = 1,2,3$). Each species alone has a unique globally stable positive equilibrium, giving semitrivial equilibria $(\boldsymbol u^*, \boldsymbol 0)$ and $(\boldsymbol 0, \boldsymbol v^*)$.

**Theorem.** Fix the resident's rates $d_1, q_1 > 0$ and define

$$G_{11} = \left\{(d,q) : d \ge d_1,\ q \ge \tfrac{q_1}{d_1}d\right\}\setminus\{(d_1,q_1)\}.$$

If $(d_2, q_2) \in G_{11}$ (species $\boldsymbol v$ disperses more and drifts proportionally more), then $(\boldsymbol u^*, \boldsymbol 0)$ is globally asymptotically stable: $\boldsymbol u$ wins.

## Expansion

The system is competitive, so by monotone dynamical systems theory the global outcome follows once one semitrivial equilibrium is unstable, the other is stable, and no coexistence equilibrium exists. Because favorable habitat is upstream, faster drift is costly: a mutant that disperses at least as fast and drifts at least proportionally more than the resident ($(d_2, q_2) \in G_{11}$) cannot invade (Corollary 3.12(i)).

## Sources

- Shanshan Chen, Jie Liu and Yixiang Wu, "On the impact of spatial heterogeneity and drift rate in a three-patch two-species Lotka–Volterra competition model over a stream", Zeitschrift für angewandte Mathematik und Physik 74 (2023), 117, <https://doi.org/10.1007/s00033-023-02009-6>; numbering as in arXiv:2301.06640: Corollary 3.12(i).
