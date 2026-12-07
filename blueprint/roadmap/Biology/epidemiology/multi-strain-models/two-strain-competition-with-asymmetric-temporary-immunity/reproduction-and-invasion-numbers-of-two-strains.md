# Reproduction and invasion numbers of two strains

This page fixes the reproduction numbers of a two-strain model in which the two strains give temporary immunity of different lengths and strain 2 gives partial cross-protection against strain 1. It includes the numbers that measure whether each strain can invade a population where the other strain is endemic.

**Model.** A population of constant size $N$ is split into susceptibles $S$, individuals infected with strain $j\in\{1,2\}$ ($I_j$) and individuals temporarily immune after strain $j$ ($R_j$). Strain $j$ has transmission rate $\beta_j>0$, recovery rate $\gamma_j>0$ and immunity-waning rate $\sigma_j>0$ (mean immunity period $\sigma_j^{-1}$), and $N>0$. Recovery from strain 1 gives no protection against strain 2, while recovery from strain 2 protects against strain 1 with degree $\epsilon\in[0,1]$:

$$\begin{aligned}
\dot S&=-\tfrac{S}{N}(\beta_1I_1+\beta_2I_2)+\sigma_1R_1+\sigma_2R_2,\\
\dot I_1&=\tfrac{\beta_1}{N}I_1\big(S+(1-\epsilon)R_2\big)-\gamma_1I_1,\qquad \dot I_2=\tfrac{\beta_2}{N}I_2(S+R_1)-\gamma_2I_2,\\
\dot R_1&=\gamma_1I_1-\sigma_1R_1-\tfrac{\beta_2}{N}R_1I_2,\qquad \dot R_2=\gamma_2I_2-\sigma_2R_2-\tfrac{\beta_1}{N}(1-\epsilon)R_2I_1 .
\end{aligned}$$

**Definition.** For this model, $\mathscr{R}_j=\beta_j/\gamma_j$, $\mathscr{R}_0=\max\{\mathscr{R}_1,\mathscr{R}_2\}$, and the invasion numbers
$$\mathscr{R}_{21}=\frac{\mathscr{R}_2}{\mathscr{R}_1}\cdot\frac{\beta_1+\sigma_1}{\gamma_1+\sigma_1},\qquad \mathscr{R}_{12}=\frac{\mathscr{R}_1}{\mathscr{R}_2}\cdot\frac{(1-\epsilon)\beta_2+\epsilon\gamma_2+\sigma_2}{\gamma_2+\sigma_2},$$
the expected secondary cases of strain 2 (resp. 1) introduced into a population at the endemic equilibrium of strain 1 (resp. 2) alone.

## Expansion

At the strain-1-only equilibrium the susceptible pool available to strain 2 is $S+R_1$, because strain-1 immunity does not protect against strain 2; at that equilibrium $S^*+R_1^*=N\frac{\beta_1+\sigma_1}{\mathscr{R}_1(\gamma_1+\sigma_1)}$, so strain 2 has invasion number $\mathscr{R}_2(S^*+R_1^*)/N=\mathscr{R}_{21}$ by the next-generation method. Symmetrically, strain 1 sees only $S+(1-\epsilon)R_2$ at the strain-2 equilibrium.

## Sources

- Matthew D. Johnston, Bruce Pell and David A. Rubel, "A two-strain model of infectious disease spread with asymmetric temporary immunity periods and partial cross-immunity", Mathematical Biosciences and Engineering 20 (2023), 16083–16113, <https://doi.org/10.3934/mbe.2023718>; numbering as in arXiv:2306.15011: Eq. (10) and Appendix A.
