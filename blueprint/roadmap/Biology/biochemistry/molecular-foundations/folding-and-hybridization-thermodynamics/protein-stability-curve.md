# Protein stability curve with constant heat-capacity change

Under a constant heat-capacity change $\Delta C_p$, integrating $d\Delta H^\circ/dT = \Delta C_p$ and $d\Delta S^\circ/dT = \Delta C_p/T$ from a melting temperature $T_m$ gives the Gibbs–Helmholtz protein stability curve $\Delta G^\circ(T)$, whose curvature is $-\Delta C_p/T$ and whose equilibrium constant obeys $d\ln K_{NU}/dT = \Delta H^\circ(T)/(R T^2)$.

**Setting.** Work in the constant-$\Delta C_p$ specialization of the [two-state unimolecular unfolding equilibrium model](two-state-unfolding-model.md) with gas constant $R > 0$ and constant heat-capacity change $\Delta C_p \in \mathbb{R}$. Assume there exists a melting temperature $T_m > 0$ at which $\Delta G^\circ(T_m) = 0$, and write $\Delta H_0 = \Delta H^\circ(T_m) \in \mathbb{R}$ for the unfolding enthalpy at $T_m$.

**Theorem.**

1. *Integrated enthalpy, entropy, and stability curve.* For every $T > 0$,

    $$
    \Delta H^\circ(T) = \Delta H_0 + \Delta C_p(T - T_m), \qquad \Delta S^\circ(T) = \frac{\Delta H_0}{T_m} + \Delta C_p\ln\frac{T}{T_m},
    $$

    $$
    \Delta G^\circ(T) = -R T \ln K_{NU}(T) = \Delta H_0\left(1 - \frac{T}{T_m}\right) + \Delta C_p\left(T - T_m - T\ln\frac{T}{T_m}\right).
    $$

    When $\Delta C_p = 0$, $\Delta G^\circ(T) = \Delta H_0(1 - T/T_m)$, recovering the constant-enthalpy specialization of [two-state unfolding equilibrium and the van 't Hoff slope at the melting temperature](two-state-unfolding-and-the-van-t-hoff-slope.md).

2. *Curvature and temperature-dependent van 't Hoff equation.* For every $T > 0$,

    $$
    \frac{d^2\Delta G^\circ}{dT^2} = -\frac{\Delta C_p}{T}, \qquad \frac{d\ln K_{NU}}{dT} = \frac{\Delta H^\circ(T)}{R T^2}.
    $$

    In particular, whenever $\Delta C_p > 0$, $\Delta G^\circ$ is strictly concave on $(0, \infty)$.

## Depends on

- [Two-state unimolecular unfolding equilibrium model](two-state-unfolding-model.md)
- [Two-state unfolding equilibrium and the van 't Hoff slope at the melting temperature](two-state-unfolding-and-the-van-t-hoff-slope.md)

## Proof depends on

- [Two-state unimolecular unfolding equilibrium model](two-state-unfolding-model.md)

## Proof sketch

Since $\Delta G^\circ(T_m) = 0$, the identity $\Delta G^\circ = \Delta H^\circ - T\Delta S^\circ$ gives $\Delta S^\circ(T_m) = \Delta H_0/T_m$. Integrating $d\Delta H^\circ/dT = \Delta C_p$ and $d\Delta S^\circ/dT = \Delta C_p/T$ from $T_m$ to $T > 0$ yields $\Delta H^\circ(T)$ and $\Delta S^\circ(T)$, and forming $\Delta G^\circ(T) = \Delta H^\circ(T) - T\Delta S^\circ(T)$ yields part 1. Differentiating $\Delta G^\circ(T)$ once cancels the $\Delta C_p$ terms to leave $d\Delta G^\circ/dT = -\Delta S^\circ(T)$, and differentiating again yields $d^2\Delta G^\circ/dT^2 = -\Delta C_p/T$ (strictly negative on $(0, \infty)$ when $\Delta C_p > 0$). Differentiating $\ln K_{NU}(T) = -\Delta G^\circ(T)/(R T)$ gives

$$
\frac{d\ln K_{NU}}{dT} = -\frac{T(-\Delta S^\circ(T)) - \Delta G^\circ(T)}{R T^2} = \frac{\Delta G^\circ(T) + T\Delta S^\circ(T)}{R T^2} = \frac{\Delta H^\circ(T)}{R T^2},
$$

proving part 2.

## Sources

- J. Seelig and A. Seelig, "Protein unfolding—thermodynamic perspectives and unfolding models", *International Journal of Molecular Sciences* 24(6) (2023), 5457, <https://doi.org/10.3390/ijms24065457> (PMC10049513): section "2.2.1. Chemical Equilibrium Two-State Models", Eqs. (8)–(10) ($\Delta H_{NU}(T)$, $\Delta S_{NU}(T)$, and $\Delta G_{NU}(T)$).
- D. Sanfelice and P. A. Temussi, "Cold denaturation as a tool to measure protein stability", *Biophysical Chemistry* 208 (2016), 4–8, <https://doi.org/10.1016/j.bpc.2015.05.007> (PMC4671483): section "Introduction", Eq. (1) (Gibbs–Helmholtz stability curve), and section "Cold denaturation" (curvature $-\Delta C_p/T$).
- P. Masson and S. Lushchekina, "Conformational stability and denaturation processes of proteins investigated by electrophoresis under extreme conditions", *Molecules* 27(20) (2022), 6861, <https://doi.org/10.3390/molecules27206861> (PMC9610776): section "6.1. Experimental Techniques", Eq. (18) ($\partial\ln K_U/\partial(1/T) = -\Delta H_U/R$, equivalently $d\ln K_{NU}/dT = \Delta H^\circ(T)/(R T^2)$).
