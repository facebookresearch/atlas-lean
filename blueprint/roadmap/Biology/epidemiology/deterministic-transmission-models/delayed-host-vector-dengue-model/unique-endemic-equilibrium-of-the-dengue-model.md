# Unique endemic equilibrium of the dengue model

This page asks when the nondimensional host–vector dengue model with incubation and recovery delays has an equilibrium at which the disease persists in both hosts and vectors. The answer is given in terms of the basic reproduction number of the model.

**Model (nondimensional).** Hosts $S_h,E_h,I_h,R_h$ (susceptible, exposed, infectious, recovered) and vectors $S_v,E_v,I_v$ (susceptible, exposed, infectious) satisfy

$$\dot S_h=1+\omega R_h-\lambda_hS_h-S_h,\quad \dot E_h=\alpha_1\lambda_hS_h-\sigma_hE_h,\quad \dot I_h=E_h-\xi_hI_h,\quad \dot R_h=I_h-\eta_hR_h,$$

$$\dot S_v=1-\lambda_vS_v-c_{1v}S_v,\quad \dot E_v=\alpha_2\lambda_vS_v-c_{2v}E_v,\quad \dot I_v=E_v-c_{1v}I_v,$$

with saturating forces of infection carrying the incubation delays $\tau_h$ (in hosts) and $\tau_v$ (in vectors),

$$\lambda_h=\frac{b_{1h}I_v(t-\tau_h)}{1+I_v(t-\tau_h)},\qquad \lambda_v=\frac{b_{1v}I_h(t-\tau_v)}{1+I_h(t-\tau_v)},$$

and recovery delayed by $\tau_r$ ($I_h$ replaced by $I_h(t-\tau_r)$ in the outflow terms). Time is measured in units of the human lifetime. $\omega$ is the rate of loss of immunity. $b_{1h}$ and $b_{1v}$ are the scaled vector-to-host and host-to-vector transmission coefficients (biting rate times transmission probability). $\alpha_1$ and $\alpha_2$ are the scaled factors with which new infections enter $E_h$ and $E_v$. $\sigma_h$, $\xi_h$ and $\eta_h$ are the scaled exit rates from $E_h$, $I_h$ and $R_h$. $c_{1v}$ is the scaled exit rate from $S_v$ and $I_v$, and $c_{2v}$ is the one from $E_v$. After scaling, $\sigma_h,\xi_h,\eta_h,c_{1v},c_{2v}>1$.

The equilibria do not depend on the delays. The disease-free equilibrium is $(1,0,0,0,1/c_{1v},0,0)$. An endemic equilibrium is an equilibrium whose seven components are all positive. $R_0$ is the basic reproduction number of [Closed form of R0 for the SEIRS–SEI dengue model](closed-form-of-r0-for-the-seirs-sei-dengue-model.md),

$$R_0=\sqrt{\frac{b_{1h}b_{1v}\,\alpha_1\alpha_2}{\sigma_h\,\xi_h\,c_{1v}^2\,c_{2v}}}.$$

**Theorem.** For the nondimensional system, if $\sigma_h\xi_h\eta_h>\alpha_1\omega$, a unique positive endemic equilibrium exists iff $R_0>1$.

## Depends on

- [Closed form of R0 for the SEIRS–SEI dengue model](closed-form-of-r0-for-the-seirs-sei-dengue-model.md)

## Proof depends on

- [Closed form of R0 for the SEIRS–SEI dengue model](closed-form-of-r0-for-the-seirs-sei-dengue-model.md)

## Sources

- B. Gürbüz, A. Gökçe, S. I. Oke, M. O. Adeniyi, "Dynamical behavior and bifurcation analysis for a theoretical model of dengue fever transmission with incubation period and delayed recovery", *Mathematics and Computers in Simulation* 234 (2025), 497–513, Theorem 1, <https://doi.org/10.1016/j.matcom.2025.03.008> (preprint arXiv:2503.07875).
