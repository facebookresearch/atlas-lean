# HIV submodel disease-free state: global stability

This page concerns the HIV-only submodel of an HIV–TB co-infection model with treatment, which is obtained by removing all TB-related classes. It asks when the HIV-free state of this submodel attracts every solution with biologically meaningful initial data.

**Setting.** A population with recruitment $\Lambda$ and natural death rate $d$ consists of susceptibles $S$, HIV-infected individuals $H$ and HIV-infected individuals under treatment $H^T$, with $N = S + H + H^T$. Here $\lambda\sigma$ is the effective HIV contact rate, HIV is treated at rate $r_2$, and $d_H$ is the HIV-induced death rate. People under treatment do not transmit HIV. The HIV-only submodel is

$$ \dot S = \Lambda - \frac{\lambda\sigma S H}{N} - dS, \quad \dot H = \frac{\lambda\sigma S H}{N} - (r_2+d+d_H)H, \quad \dot H^T = r_2 H - (d+d_H)H^T. $$

It is studied on the region $D_2 = \{(S, H, H^T) \in \mathbb R_+^3 : N \le \Lambda/d\}$, which is positively invariant. Its disease-free equilibrium is $E_0^H = (S, H, H^T) = (\Lambda/d, 0, 0)$, where $N = \Lambda/d$, and its reproduction number is

$$ \mathcal R_0^H = \frac{\lambda\sigma}{r_2+d+d_H}. $$

**Theorem.** In the HIV-only submodel, with reproduction number $\mathcal R_0^H$ and solutions in $D_2$, the disease-free equilibrium is globally asymptotically stable when its reproduction number is below $1$.

## Expansion

Global stability follows the Castillo-Chavez decomposition. The uninfected subsystem $\dot S = \Lambda - dS$ converges to $\Lambda/d$, and the infected subsystem for $\mathbf I = (H, H^T)$ is $A\mathbf I - \hat G$, with $A$ a Metzler matrix and $\hat G = (\lambda\sigma H(1 - S/N), 0) \ge 0$ because $S \le N$. Treatment enters the threshold only through $r_2$, so treating HIV-only cases lowers $\mathcal R_0^H$ directly.

## Depends on

- [Next-generation basic reproduction number](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- Sachin Kumar and Shikha Jain, "Assessing the Effects of Treatment in HIV-TB Co-infection Model", arXiv:1709.10353 (2017): Section 4.1 (HIV submodel, Theorem 4.2). <https://doi.org/10.48550/arXiv.1709.10353> Published version: Eur. Phys. J. Plus (2018) 133: 294, <https://doi.org/10.1140/epjp/i2018-12117-8>.
