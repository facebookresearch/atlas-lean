# Instability of the healthy tumour-immune state

This page asks whether the healthy state, with no tumour cells, no immune cells and no cytokines, is stable in the space-homogeneous ODE reduction of a size-structured tumour-immune model with antitumour and protumour immune cells.

**Model.** In the space-homogeneous reduction of the size-structured tumour-immune model with constant growth rate $V$, constant division rate $a>0$, activation $g(\mu_1)=\mu_1$, and constant source $S$, the tumour cell number $\mu_0$, tumour mass $\mu_1$, effector cells $c$, protumour cells $c_r$ and cytokines $I$ satisfy

$$
\begin{aligned}
\mu_0'&=\mu_0(a-\delta c), & \mu_1'&=V(1+b_1c_r)\mu_0-\delta\mu_1c,\\
c'&=\mu_1S-\gamma c-k_rcI-k_cc\,c_r, & c_r'&=k_rcI-\gamma_rc_r,\qquad I'=\psi(\mu_1)-\tau I,
\end{aligned}
$$

where $\psi(\mu_1)=\bar\psi(\mu_1-m)_+$ switches on cytokine production above a critical mass $m>0$, and all rates are positive.

Here $V$ is the growth rate of the tumour cells and $a$ is their division rate. $\delta$ is the strength of the killing of tumour cells by effector cells, and $b_1$ is the enhancement of tumour growth by protumour cells. $S$ is the source of naive immune cells from which effector cells are activated. $\gamma$ and $\gamma_r$ are the death rates of effector and protumour cells. $k_r$ is the rate at which cytokines convert effector cells into protumour cells, and $k_c$ is the rate at which protumour cells suppress effector cells. $\bar\psi>0$ is the cytokine production constant, $\tau$ is the damping rate of cytokines, and $(x)_+=\max(x,0)$.

The healthy state is the state $(\mu_0,\mu_1,c,c_r,I)=(0,0,0,0,0)$. The Jacobian at a state is the matrix of partial derivatives of the right-hand side of the system with respect to $(\mu_0,\mu_1,c,c_r,I)$, evaluated at that state. A state is linearly unstable when its Jacobian has an eigenvalue with positive real part.

**Theorem.** The healthy state $(0,0,0,0,0)$ is linearly unstable (its Jacobian has eigenvalue $a>0$).

## Depends on

None.

## Proof depends on

None.

## Sources

- Atsou K, Anjuère F, Braud VM, Goudon T. A size and space structured model of tumor growth describes a key role for protumor immune cells in breaking equilibrium states in tumorigenesis. *PLoS ONE* (2021) e0259291. <https://doi.org/10.1371/journal.pone.0259291>. PMCID: PMC8608488. Section *A simplified model to assess the role of the parameters on damping and escape*, healthy state (H) and the remark that $J^H$ has a positive eigenvalue.
