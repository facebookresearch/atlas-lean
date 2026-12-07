# Invariant region of the reduced planar system

This page concerns the quasi-steady-state reduction of the two-strain model, in which the original strain is held at its steady state given the emerging strain. It asks whether the resulting planar switching system keeps its solutions in the physically meaningful region.

**Model.** A population of constant size $N$ is split into susceptibles $S$, individuals infected with strain $j\in\{1,2\}$ ($I_j$) and individuals temporarily immune after strain $j$ ($R_j$). Strain $j$ has transmission rate $\beta_j>0$, recovery rate $\gamma_j>0$ and immunity-waning rate $\sigma_j>0$ (mean immunity period $\sigma_j^{-1}$), and $N>0$. Recovery from strain 1 gives no protection against strain 2, while recovery from strain 2 protects against strain 1 with degree $\epsilon\in[0,1]$:

$$\begin{aligned}
\dot S&=-\tfrac{S}{N}(\beta_1I_1+\beta_2I_2)+\sigma_1R_1+\sigma_2R_2,\\
\dot I_1&=\tfrac{\beta_1}{N}I_1\big(S+(1-\epsilon)R_2\big)-\gamma_1I_1,\qquad \dot I_2=\tfrac{\beta_2}{N}I_2(S+R_1)-\gamma_2I_2,\\
\dot R_1&=\gamma_1I_1-\sigma_1R_1-\tfrac{\beta_2}{N}R_1I_2,\qquad \dot R_2=\gamma_2I_2-\sigma_2R_2-\tfrac{\beta_1}{N}(1-\epsilon)R_2I_1 .
\end{aligned}$$

**Quasi-steady-state reduction.** Let $\mathscr R_1=\beta_1/\gamma_1$. Setting $\dot I_1=\dot R_1=0$ and solving for strain 1 given $(I_2,R_2)$ gives $I_1=\omega(I_2,R_2)$, where
$$\omega(I_2,R_2)=\begin{cases}\dfrac{\big(N(\beta_1-\gamma_1)-\beta_1I_2-\beta_1\epsilon R_2\big)(\beta_2I_2+N\sigma_1)}{\beta_1\big(\beta_2I_2+N(\gamma_1+\sigma_1)\big)}, & I_2+\epsilon R_2<N\big(1-\tfrac1{\mathscr R_1}\big),\\ 0, & \text{otherwise}.\end{cases}$$
The *reduced planar system* is
$$\dot I_2=\tfrac{\beta_2}{N}\big(N-\omega(I_2,R_2)-I_2-R_2\big)I_2-\gamma_2I_2,\qquad \dot R_2=\gamma_2I_2-\sigma_2R_2-\tfrac{\beta_1}{N}(1-\epsilon)\,\omega(I_2,R_2)\,R_2 .$$

**Theorem.** The reduced planar system leaves $\Lambda=\{I_2,R_2\ge0,\ I_2+R_2\le N\}$ invariant.

## Sources

- Matthew D. Johnston, Bruce Pell and David A. Rubel, "A two-strain model of infectious disease spread with asymmetric temporary immunity periods and partial cross-immunity", Mathematical Biosciences and Engineering 20 (2023), 16083–16113, <https://doi.org/10.3934/mbe.2023718>; numbering as in arXiv:2306.15011: Theorem 2.
