# Delayed recovery destabilizes the dengue DFE

This page asks whether the threshold $R_0<1$ for stability of the disease-free state still holds in the nondimensional host–vector dengue model when infectious hosts start to recover only after a delay $\tau_r$.

**Model (nondimensional).** Hosts $S_h,E_h,I_h,R_h$ (susceptible, exposed, infectious, recovered) and vectors $S_v,E_v,I_v$ (susceptible, exposed, infectious) satisfy

$$\dot S_h=1+\omega R_h-\lambda_hS_h-S_h,\quad \dot E_h=\alpha_1\lambda_hS_h-\sigma_hE_h,\quad \dot I_h=E_h-\xi_hI_h,\quad \dot R_h=I_h-\eta_hR_h,$$

$$\dot S_v=1-\lambda_vS_v-c_{1v}S_v,\quad \dot E_v=\alpha_2\lambda_vS_v-c_{2v}E_v,\quad \dot I_v=E_v-c_{1v}I_v,$$

with saturating forces of infection carrying the incubation delays $\tau_h$ (in hosts) and $\tau_v$ (in vectors),

$$\lambda_h=\frac{b_{1h}I_v(t-\tau_h)}{1+I_v(t-\tau_h)},\qquad \lambda_v=\frac{b_{1v}I_h(t-\tau_v)}{1+I_h(t-\tau_v)},$$

and recovery delayed by $\tau_r$ ($I_h$ replaced by $I_h(t-\tau_r)$ in the outflow terms). Time is measured in units of the human lifetime. $\omega$ is the rate of loss of immunity. $b_{1h}$ and $b_{1v}$ are the scaled vector-to-host and host-to-vector transmission coefficients (biting rate times transmission probability). $\alpha_1$ and $\alpha_2$ are the scaled factors with which new infections enter $E_h$ and $E_v$. $\sigma_h$, $\xi_h$ and $\eta_h$ are the scaled exit rates from $E_h$, $I_h$ and $R_h$. $c_{1v}$ is the scaled exit rate from $S_v$ and $I_v$, and $c_{2v}$ is the one from $E_v$. After scaling, $\sigma_h,\xi_h,\eta_h,c_{1v},c_{2v}>1$.

The disease-free equilibrium is $(1,0,0,0,1/c_{1v},0,0)$. The linearization of the model at this equilibrium is a linear delay system. Its characteristic roots $\lambda$ solve $\det\big(\lambda I_7-J_0-\sum_{i\in\{h,v,r\}}J_{\tau_i}e^{-\lambda\tau_i}\big)=0$. Here $J_0$ is the Jacobian with respect to the current state, and $J_{\tau_i}$ is the Jacobian with respect to the state delayed by $\tau_i$. The equilibrium is unstable if a root has positive real part. $R_0$ is the basic reproduction number of [Closed form of R0 for the SEIRS–SEI dengue model](closed-form-of-r0-for-the-seirs-sei-dengue-model.md),

$$R_0=\sqrt{\frac{b_{1h}b_{1v}\,\alpha_1\alpha_2}{\sigma_h\,\xi_h\,c_{1v}^2\,c_{2v}}}.$$

**Theorem.** The threshold $R_0<1$ for stability of the disease-free equilibrium fails for the delayed model. When transmission vanishes ($b_{1h}b_{1v}\to0$), the linearization at the disease-free equilibrium has the factor $\lambda+\xi_he^{-\lambda\tau_r}$ coming from the delayed recovery term, which has roots with positive real part iff $\xi_h\tau_r>\pi/2$. By continuity of the roots, if $\xi_h\tau_r>\pi/2$ the disease-free equilibrium is unstable for all sufficiently small $b_{1h}b_{1v}$, where $R_0<1$.

## Depends on

- [Closed form of R0 for the SEIRS–SEI dengue model](closed-form-of-r0-for-the-seirs-sei-dengue-model.md)

## Proof depends on

- [Closed form of R0 for the SEIRS–SEI dengue model](closed-form-of-r0-for-the-seirs-sei-dengue-model.md)

## Expansion

The recovery delay does not change the equilibria, so it does not enter $R_0$. The recovery delay can still change the stability of the disease-free equilibrium, as above.

## Sources

- B. Gürbüz, A. Gökçe, S. I. Oke, M. O. Adeniyi, "Dynamical behavior and bifurcation analysis for a theoretical model of dengue fever transmission with incubation period and delayed recovery", *Mathematics and Computers in Simulation* 234 (2025), 497–513, Section 5, subsection Disease free equilibrium (DFE), Eqs. (DFi)–(DF2i), <https://doi.org/10.1016/j.matcom.2025.03.008> (preprint arXiv:2503.07875).
