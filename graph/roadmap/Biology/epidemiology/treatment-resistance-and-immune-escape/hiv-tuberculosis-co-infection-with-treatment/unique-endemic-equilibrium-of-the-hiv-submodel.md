# Unique endemic equilibrium of the HIV submodel

This page concerns the HIV-only submodel of an HIV–TB co-infection model with treatment. It asks when this submodel has an equilibrium at which HIV persists in the population, and how many such equilibria it has.

**Setting.** A population with recruitment $\Lambda$ and natural death rate $d$ consists of susceptibles $S$, HIV-infected individuals $H$ and HIV-infected individuals under treatment $H^T$, with $N = S + H + H^T$. Here $\lambda\sigma$ is the effective HIV contact rate, HIV is treated at rate $r_2$, and $d_H$ is the HIV-induced death rate. People under treatment do not transmit HIV. The HIV-only submodel is

$$ \dot S = \Lambda - \frac{\lambda\sigma S H}{N} - dS, \quad \dot H = \frac{\lambda\sigma S H}{N} - (r_2+d+d_H)H, \quad \dot H^T = r_2 H - (d+d_H)H^T. $$

Its reproduction number, computed at the disease-free state $S = \Lambda/d$ where $N = \Lambda/d$, is

$$ \mathcal R_0^H = \frac{\lambda\sigma}{r_2+d+d_H}. $$

An endemic equilibrium is an equilibrium $E_1^H = (\tilde S, \tilde H, \tilde H^T)$ of the submodel with $\tilde H > 0$, so that the force of infection $\lambda\sigma \tilde H/N$ is positive.

**Theorem.** When $\mathcal R_0^H > 1$ there is a unique endemic equilibrium $E_1^H$ of the HIV-only submodel.

## Depends on

- [Next-generation basic reproduction number](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- Sachin Kumar and Shikha Jain, "Assessing the Effects of Treatment in HIV-TB Co-infection Model", arXiv:1709.10353 (2017): Section 2 (model), Section 4 (HIV submodel, Theorem 4.3). <https://doi.org/10.48550/arXiv.1709.10353> Published version: Eur. Phys. J. Plus (2018) 133: 294, <https://doi.org/10.1140/epjp/i2018-12117-8>.
