# Positivity and invariance in the HIV–TB model

This page concerns the twelve-compartment model of HIV and tuberculosis (TB) co-infection with treatment. It asks whether the model's solutions stay biologically meaningful, that is, non-negative, with the total population kept within the bound set by recruitment and natural death.

**Model.** A population with recruitment $\Lambda$ and natural death rate $d$ is split into susceptibles $S$; TB-only classes (latent $T_L$, active $T_I$, under treatment $T_T$); HIV-only classes ($H$, HIV with latent TB $H_L$, HIV under treatment $H^T$); and co-infected classes ($C$, and co-infected under TB treatment in early and late phase, without ($C_1, C_2$) or with ($C_1^T, C_2^T$) antiretroviral therapy). The total population is $N = S + T_L + T_I + T_T + H + H_L + H^T + C + C_1 + C_2 + C_1^T + C_2^T$. The forces of infection are

$$ \lambda_T = \beta e\,\frac{T_I + C}{N}, \qquad \lambda_H = \lambda\sigma\,\frac{H + H_L + C + C_1 + C_2}{N}, $$

where $\beta e$ and $\lambda\sigma$ are the effective TB and HIV contact rates. Latent TB progresses at rate $k_1$ without HIV ($k_2$ with HIV), active TB is treated at rate $r$ and treated individuals recover to $S$ at rate $r_1$, HIV is treated at rate $r_2$, and $d_T, d_H$ are disease-induced death rates. Co-infected individuals with active TB start TB treatment at rate $r_3$. TB treatment passes from its early to its late phase at rate $\rho_1$ and from its late phase to completion at rate $\rho_2$. Antiretroviral therapy starts at rate $\eta_1$ during the early phase and at rate $\eta_2$ during the late phase of TB treatment. $d_H^T$ is the death rate due to immune reconstitution inflammatory syndrome (IRIS) under co-treatment, $\gamma$ is the probability of IRIS in the early phase, and $\alpha = \gamma\rho_1/(\rho_1+\rho_2)$. All rates are non-negative. People under treatment for a disease do not transmit it. The full model is

$$ \dot S = \Lambda - (\lambda_T + \lambda_H) S - dS + r_1 T_T, \quad \dot T_L = \lambda_T S - (d+k_1) T_L - \lambda_H T_L, \quad \dot T_I = k_1 T_L - (d+d_T+r) T_I - \lambda_H T_I, $$

$$ \dot T_T = r T_I - (r_1+d+d_T) T_T, \quad \dot H = \lambda_H S - (r_2+d+d_H) H - \lambda_T H + \rho_2 C_2, \quad \dot H_L = \lambda_H T_L + \lambda_T H - (k_2+d+d_H) H_L, $$

$$ \dot H^T = r_2 H + \rho_2 C_2^T - (d+d_H) H^T, \quad \dot C = k_2 H_L + \lambda_H T_I - (d+d_T+d_H+r_3) C, \quad \dot C_1 = r_3 C - (\rho_1+\eta_1+d+d_H) C_1, $$

$$ \dot C_2 = \rho_1 C_1 - (\rho_2+\eta_2+d+d_H) C_2, \quad \dot C_1^T = \eta_1 C_1 - (\rho_1+d+d_H+\gamma d_H^T) C_1^T, \quad \dot C_2^T = \eta_2 C_2 + \rho_1 C_1^T - (\rho_2+d+d_H+\alpha d_H^T) C_2^T. $$

The source's displayed system leaves out the outflow $-\rho_2 C_2^T$ from $C_2^T$, although it adds $\rho_2 C_2^T$ to $H^T$. The source's flow diagram, which draws an arrow labelled $\rho_2$ from $C_2^T$ to $H^T$, and its Jacobian at the disease-free state both include this outflow, and the equation for $C_2^T$ above follows them. With it, every transfer between classes leaves $N$ unchanged, so $\dot N \le \Lambda - dN$.

**Theorem.** All solutions of the full 12-compartment model with non-negative initial data stay non-negative, and $\{N \le \Lambda/d\}$ is positively invariant.

## Depends on

None.

## Proof depends on

None.

## Sources

- Sachin Kumar and Shikha Jain, "Assessing the Effects of Treatment in HIV-TB Co-infection Model", arXiv:1709.10353 (2017): Section 2 (positivity and boundedness of solutions, Theorem 2.1). <https://doi.org/10.48550/arXiv.1709.10353> Published version: Eur. Phys. J. Plus (2018) 133: 294, <https://doi.org/10.1140/epjp/i2018-12117-8>.
