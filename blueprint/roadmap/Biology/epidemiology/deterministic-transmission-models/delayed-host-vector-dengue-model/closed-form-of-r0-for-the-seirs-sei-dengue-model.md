# Closed form of R0 for the SEIRS–SEI dengue model

This page computes the basic reproduction number of the nondimensional host–vector dengue model with incubation and recovery delays. It uses the next-generation matrix at the disease-free equilibrium and asks whether the delays enter that number.

**Model (nondimensional).** Hosts $S_h,E_h,I_h,R_h$ (susceptible, exposed, infectious, recovered) and vectors $S_v,E_v,I_v$ (susceptible, exposed, infectious) satisfy

$$\dot S_h=1+\omega R_h-\lambda_hS_h-S_h,\quad \dot E_h=\alpha_1\lambda_hS_h-\sigma_hE_h,\quad \dot I_h=E_h-\xi_hI_h,\quad \dot R_h=I_h-\eta_hR_h,$$

$$\dot S_v=1-\lambda_vS_v-c_{1v}S_v,\quad \dot E_v=\alpha_2\lambda_vS_v-c_{2v}E_v,\quad \dot I_v=E_v-c_{1v}I_v,$$

with saturating forces of infection carrying the incubation delays $\tau_h$ (in hosts) and $\tau_v$ (in vectors),

$$\lambda_h=\frac{b_{1h}I_v(t-\tau_h)}{1+I_v(t-\tau_h)},\qquad \lambda_v=\frac{b_{1v}I_h(t-\tau_v)}{1+I_h(t-\tau_v)},$$

and recovery delayed by $\tau_r$ ($I_h$ replaced by $I_h(t-\tau_r)$ in the outflow terms). Time is measured in units of the human lifetime. $\omega$ is the rate of loss of immunity. $b_{1h}$ and $b_{1v}$ are the scaled vector-to-host and host-to-vector transmission coefficients (biting rate times transmission probability). $\alpha_1$ and $\alpha_2$ are the scaled factors with which new infections enter $E_h$ and $E_v$. $\sigma_h$, $\xi_h$ and $\eta_h$ are the scaled exit rates from $E_h$, $I_h$ and $R_h$. $c_{1v}$ is the scaled exit rate from $S_v$ and $I_v$, and $c_{2v}$ is the one from $E_v$. After scaling, $\sigma_h,\xi_h,\eta_h,c_{1v},c_{2v}>1$.

The disease-free equilibrium is $(1,0,0,0,1/c_{1v},0,0)$. For the infected compartments $(E_h,I_h,E_v,I_v)$, the matrices of new infections $F$ and of transitions $V$ at this equilibrium are

$$F=\begin{pmatrix}0&0&0&\alpha_1b_{1h}\\0&0&0&0\\0&\alpha_2b_{1v}/c_{1v}&0&0\\0&0&0&0\end{pmatrix},\qquad V=\begin{pmatrix}\sigma_h&0&0&0\\-1&\xi_h&0&0\\0&0&c_{2v}&0\\0&0&-1&c_{1v}\end{pmatrix},$$

and the next-generation matrix is $FV^{-1}$.

**Theorem.** The basic reproduction number is the spectral radius of the next-generation matrix,

$$R_0=\sqrt{\frac{A_1A_3}{\eta_h\sigma_h\xi_hA_5}}=\sqrt{\frac{b_{1h}b_{1v}\,\alpha_1\alpha_2}{\sigma_h\,\xi_h\,c_{1v}^2\,c_{2v}}},\qquad A_1=b_{1v}\alpha_1\eta_h,\ A_3=b_{1h}\alpha_2,\ A_5=c_{2v}c_{1v}^2 .$$

The delays $\tau_h,\tau_v,\tau_r$ do not enter $R_0$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Expansion

At the disease-free state $S_h=1$ and $S_v=1/c_{1v}$. An infectious host lives $1/\xi_h$ and infects vectors at rate $b_{1v}/c_{1v}$. A fraction $\alpha_2$ becomes exposed, and a fraction $1/c_{2v}$ of those becomes infectious. This gives $b_{1v}\alpha_2/(\xi_hc_{1v}c_{2v})$ infectious vectors per infectious host. An infectious vector lives $1/c_{1v}$ and produces $b_{1h}\alpha_1/(c_{1v}\sigma_h)$ infectious hosts. $R_0$ is the geometric mean of the two, i.e. the square root of their product, because a generation in the next-generation matrix is one host–vector or vector–host step. The incubation delays carry no mortality and the recovery delay does not change the equilibria, so no delay enters $R_0$.

## Sources

- B. Gürbüz, A. Gökçe, S. I. Oke, M. O. Adeniyi, "Dynamical behavior and bifurcation analysis for a theoretical model of dengue fever transmission with incubation period and delayed recovery", *Mathematics and Computers in Simulation* 234 (2025), 497–513, next-generation matrix computation for the nondimensional system (21)–(27), Eq. (R0S), <https://doi.org/10.1016/j.matcom.2025.03.008> (preprint arXiv:2503.07875).
