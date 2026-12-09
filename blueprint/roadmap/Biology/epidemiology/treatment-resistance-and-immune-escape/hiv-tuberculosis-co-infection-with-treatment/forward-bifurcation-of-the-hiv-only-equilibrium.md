# Forward bifurcation of the HIV-only equilibrium

This page concerns the full HIV–TB co-infection model with treatment and its equilibrium at which HIV is present and TB is absent. It asks when that equilibrium exists and how it branches off the disease-free state as the HIV contact rate varies.

**Model.** A population with recruitment $\Lambda$ and natural death rate $d$ is split into susceptibles $S$; TB-only classes (latent $T_L$, active $T_I$, under treatment $T_T$); HIV-only classes ($H$, HIV with latent TB $H_L$, HIV under treatment $H^T$); and co-infected classes ($C$, and co-infected under TB treatment in early and late phase, without ($C_1, C_2$) or with ($C_1^T, C_2^T$) antiretroviral therapy). The total population is $N = S + T_L + T_I + T_T + H + H_L + H^T + C + C_1 + C_2 + C_1^T + C_2^T$. The forces of infection are

$$ \lambda_T = \beta e\,\frac{T_I + C}{N}, \qquad \lambda_H = \lambda\sigma\,\frac{H + H_L + C + C_1 + C_2}{N}, $$

where $\beta e$ and $\lambda\sigma$ are the effective TB and HIV contact rates. Latent TB progresses at rate $k_1$ without HIV ($k_2$ with HIV), active TB is treated at rate $r$ and treated individuals recover to $S$ at rate $r_1$, HIV is treated at rate $r_2$, and $d_T, d_H$ are disease-induced death rates. Co-infected individuals with active TB start TB treatment at rate $r_3$. TB treatment passes from its early to its late phase at rate $\rho_1$ and from its late phase to completion at rate $\rho_2$. Antiretroviral therapy starts at rate $\eta_1$ during the early phase and at rate $\eta_2$ during the late phase of TB treatment. $d_H^T$ is the death rate due to immune reconstitution inflammatory syndrome (IRIS) under co-treatment, $\gamma$ is the probability of IRIS in the early phase, and $\alpha = \gamma\rho_1/(\rho_1+\rho_2)$. People under treatment for a disease do not transmit it. The full model is

$$ \dot S = \Lambda - (\lambda_T + \lambda_H) S - dS + r_1 T_T, \quad \dot T_L = \lambda_T S - (d+k_1) T_L - \lambda_H T_L, \quad \dot T_I = k_1 T_L - (d+d_T+r) T_I - \lambda_H T_I, $$

$$ \dot T_T = r T_I - (r_1+d+d_T) T_T, \quad \dot H = \lambda_H S - (r_2+d+d_H) H - \lambda_T H + \rho_2 C_2, \quad \dot H_L = \lambda_H T_L + \lambda_T H - (k_2+d+d_H) H_L, $$

$$ \dot H^T = r_2 H + \rho_2 C_2^T - (d+d_H) H^T, \quad \dot C = k_2 H_L + \lambda_H T_I - (d+d_T+d_H+r_3) C, \quad \dot C_1 = r_3 C - (\rho_1+\eta_1+d+d_H) C_1, $$

$$ \dot C_2 = \rho_1 C_1 - (\rho_2+\eta_2+d+d_H) C_2, \quad \dot C_1^T = \eta_1 C_1 - (\rho_1+d+d_H+\gamma d_H^T) C_1^T, \quad \dot C_2^T = \eta_2 C_2 + \rho_1 C_1^T - (d+d_H+\alpha d_H^T) C_2^T. $$

The disease-free equilibrium $E_0$ has $S = \Lambda/d$ and all other classes equal to $0$, so $N = \Lambda/d$ there. The reproduction numbers are

$$ \mathcal R_0^T = \frac{\beta e\,k_1}{(d+k_1)(d+r+d_T)}, \qquad \mathcal R_0^H = \frac{\lambda\sigma}{r_2+d+d_H}. $$

The HIV-only equilibrium $E_H$ is an equilibrium of the full model with $H > 0$ at which the classes $T_L, T_I, T_T, C, C_1, C_2, C_1^T, C_2^T$ vanish. The value of $\lambda\sigma$ at which $\mathcal R_0^H = 1$ is $\lambda^* = r_2 + d + d_H$. A transcritical bifurcation is one in which a branch of equilibria crosses $E_0$ and exchanges stability with it. It is supercritical (forward) when the branch has positive infected classes for parameter values just above the threshold, where $E_0$ has become unstable.

**Theorem.** In the full model, the HIV-only equilibrium $E_H$ exists for $\mathcal R_0^H > 1 > \mathcal R_0^T$ and arises through a supercritical transcritical bifurcation at $\mathcal R_0^H = 1$, with bifurcation parameter $\lambda\sigma$.

## Expansion

The forward transcritical bifurcation comes from center-manifold theory (Castillo-Chavez–Song).

## Depends on

- [Next-generation basic reproduction number](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Unique endemic equilibrium of the HIV submodel](unique-endemic-equilibrium-of-the-hiv-submodel.md)

## Sources

- Sachin Kumar and Shikha Jain, "Assessing the Effects of Treatment in HIV-TB Co-infection Model", arXiv:1709.10353 (2017): Section 5 (full model, Theorem 5.3). <https://doi.org/10.48550/arXiv.1709.10353> Published version: Eur. Phys. J. Plus (2018) 133: 294, <https://doi.org/10.1140/epjp/i2018-12117-8>.
