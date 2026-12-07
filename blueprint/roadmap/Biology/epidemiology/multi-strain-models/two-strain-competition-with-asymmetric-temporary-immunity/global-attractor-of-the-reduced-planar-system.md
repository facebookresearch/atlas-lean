# Global attractor of the reduced planar system

This page describes the long-term behaviour of the reduced planar two-strain system for no and for full cross-immunity. It covers its steady states in the interior of the physical region, their stability, and whether the original strain survives there.

**Model.** A population of constant size $N$ is split into susceptibles $S$, individuals infected with strain $j\in\{1,2\}$ ($I_j$) and individuals temporarily immune after strain $j$ ($R_j$). Strain $j$ has transmission rate $\beta_j>0$, recovery rate $\gamma_j>0$ and immunity-waning rate $\sigma_j>0$ (mean immunity period $\sigma_j^{-1}$), and $N>0$. Recovery from strain 1 gives no protection against strain 2, while recovery from strain 2 protects against strain 1 with degree $\epsilon\in[0,1]$:

$$\begin{aligned}
\dot S&=-\tfrac{S}{N}(\beta_1I_1+\beta_2I_2)+\sigma_1R_1+\sigma_2R_2,\\
\dot I_1&=\tfrac{\beta_1}{N}I_1\big(S+(1-\epsilon)R_2\big)-\gamma_1I_1,\qquad \dot I_2=\tfrac{\beta_2}{N}I_2(S+R_1)-\gamma_2I_2,\\
\dot R_1&=\gamma_1I_1-\sigma_1R_1-\tfrac{\beta_2}{N}R_1I_2,\qquad \dot R_2=\gamma_2I_2-\sigma_2R_2-\tfrac{\beta_1}{N}(1-\epsilon)R_2I_1 .
\end{aligned}$$

**Reproduction numbers.** $\mathscr{R}_j=\beta_j/\gamma_j$ for $j=1,2$, and the invasion numbers
$$\mathscr{R}_{21}=\frac{\mathscr{R}_2}{\mathscr{R}_1}\cdot\frac{\beta_1+\sigma_1}{\gamma_1+\sigma_1},\qquad \mathscr{R}_{12}=\frac{\mathscr{R}_1}{\mathscr{R}_2}\cdot\frac{(1-\epsilon)\beta_2+\epsilon\gamma_2+\sigma_2}{\gamma_2+\sigma_2},$$
the expected secondary cases of strain 2 (resp. 1) introduced into a population at the endemic equilibrium of strain 1 (resp. 2) alone.

**Quasi-steady-state reduction.** Setting $\dot I_1=\dot R_1=0$ and solving for strain 1 given $(I_2,R_2)$ gives $I_1=\omega(I_2,R_2)$, where
$$\omega(I_2,R_2)=\begin{cases}\dfrac{\big(N(\beta_1-\gamma_1)-\beta_1I_2-\beta_1\epsilon R_2\big)(\beta_2I_2+N\sigma_1)}{\beta_1\big(\beta_2I_2+N(\gamma_1+\sigma_1)\big)}, & I_2+\epsilon R_2<N\big(1-\tfrac1{\mathscr R_1}\big),\\ 0, & \text{otherwise}.\end{cases}$$
The *reduced planar system* is
$$\dot I_2=\tfrac{\beta_2}{N}\big(N-\omega(I_2,R_2)-I_2-R_2\big)I_2-\gamma_2I_2,\qquad \dot R_2=\gamma_2I_2-\sigma_2R_2-\tfrac{\beta_1}{N}(1-\epsilon)\,\omega(I_2,R_2)\,R_2 .$$
Let $\Lambda=\{I_2,R_2\ge0,\ I_2+R_2\le N\}$. The $I_2$-nullcline is the curve where $\dot I_2=0$, and the $R_2$-nullcline is the curve where $\dot R_2=0$. An interior trajectory is a solution that starts in the interior of $\Lambda$. At an interior steady state $(\bar I_2,\bar R_2)$, the level of the original strain (strain 1) is $\bar I_1=\omega(\bar I_2,\bar R_2)$.

**Theorem.** For the reduced planar system, if $\mathscr{R}_1,\mathscr{R}_2,\mathscr{R}_{21}>1$ and $\epsilon\in\{0,1\}$, its nullclines intersect exactly once in the interior of $\Lambda$, at a locally exponentially stable state that attracts every interior trajectory. At that state the original strain persists ($\bar I_1>0$, with $\bar I_2+\epsilon\bar R_2<N(1-1/\mathscr{R}_1)$) if $\mathscr{R}_{12}>1$, and is excluded ($\bar I_1=0$) if $\mathscr{R}_{12}<1$.

## Expansion

In the reduced model, the nullcline monotonicity and a modified Dulac criterion (valid across the curve where $\omega$ switches between its endemic branch and $0$) exclude periodic orbits, so the unique interior state is globally attracting in $\Lambda$.

## Sources

- Matthew D. Johnston, Bruce Pell and David A. Rubel, "A two-strain model of infectious disease spread with asymmetric temporary immunity periods and partial cross-immunity", Mathematical Biosciences and Engineering 20 (2023), 16083–16113, <https://doi.org/10.3934/mbe.2023718>; numbering as in arXiv:2306.15011: Theorem 3.
