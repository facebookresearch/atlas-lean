# Heat capacity of a two-state unfolding transition

In the constant-$\Delta C_p$ two-state unfolding model, the native-baseline excess heat capacity is $C_p(T) = \Delta H^\circ(T)\,d\Theta_U/dT + \Theta_U(T)\Delta C_p$; when $\Delta C_p = 0$, its integral over $[T_1, T_2]$ equals $\Delta H^\circ(\Theta_U(T_2) - \Theta_U(T_1))$.

**Setting.** Work in the constant-$\Delta C_p$ specialization of the [two-state unimolecular unfolding equilibrium model](../two-state-unfolding-model/two-state-unfolding-model.md) with gas constant $R > 0$, unfolding enthalpy $\Delta H^\circ(T)$ and stability curve from the [protein stability curve with constant heat-capacity change](protein-stability-curve.md), unfolded fraction $\Theta_U(T) = K_{NU}(T)/(1 + K_{NU}(T))$, and native-baseline excess heat capacity $C_p(T) = \frac{d}{dT}(\Theta_U(T)\Delta H^\circ(T))$ for $T > 0$.

**Theorem.**

1. *General constant-$\Delta C_p$ excess heat capacity and window integral.* For every $T > 0$,

    $$
    C_p(T) = \Delta H^\circ(T)\,\frac{d\Theta_U}{dT} + \Theta_U(T)\,\Delta C_p = \Theta_U(T)\big(1 - \Theta_U(T)\big)\,\frac{\Delta H^\circ(T)^2}{R T^2} + \Theta_U(T)\,\Delta C_p,
    $$

    where $d\Theta_U/dT = \Theta_U(1 - \Theta_U)\Delta H^\circ(T)/(R T^2)$. For any temperature window $0 < T_1 < T_2$,

    $$
    \int_{T_1}^{T_2} C_p(T)\,dT = \Theta_U(T_2)\,\Delta H^\circ(T_2) - \Theta_U(T_1)\,\Delta H^\circ(T_1).
    $$

2. *Zero-$\Delta C_p$ specialization.* When $\Delta C_p = 0$ (constant $\Delta H^\circ, \Delta S^\circ$) and a positive melting temperature $T_m = \Delta H^\circ/\Delta S^\circ > 0$ exists,

    $$
    C_p(T) = \frac{(\Delta H^\circ)^2}{R T^2}\,\Theta_U(T)\big(1 - \Theta_U(T)\big) \qquad (T > 0),
    $$

    and for any $0 < T_1 < T_2$,

    $$
    \int_{T_1}^{T_2} C_p(T)\,dT = \Delta H^\circ\big(\Theta_U(T_2) - \Theta_U(T_1)\big).
    $$

## Depends on

- [Two-state unimolecular unfolding equilibrium model](../two-state-unfolding-model/two-state-unfolding-model.md)
- [Constant heat-capacity change](../two-state-unfolding-model/has-constant-heat-capacity-change.md)
- [Equilibrium constant](../two-state-unfolding-model/equilibrium-constant.md)
- [Unfolded fraction](../two-state-unfolding-model/unfolded-fraction.md)
- [Excess heat capacity](../two-state-unfolding-model/excess-heat-capacity.md)
- [Two-state unfolding equilibrium and the van 't Hoff slope at the melting temperature](two-state-unfolding-and-the-van-t-hoff-slope.md)
- [Protein stability curve with constant heat-capacity change](protein-stability-curve.md)

## Proof depends on

- [Positivity of the equilibrium constant](../two-state-unfolding-model/equilibrium-constant-pos.md)
- [Constant enthalpy and entropy for zero heat-capacity change](../two-state-unfolding-model/enthalpy-entropy-constant-of-zero.md)
- [Excess enthalpy](../two-state-unfolding-model/excess-enthalpy.md)
- [Differentiability of the excess enthalpy](../two-state-unfolding-model/differentiable-at-excess-enthalpy.md)
- [Two-state unfolding equilibrium and the van 't Hoff slope at the melting temperature](two-state-unfolding-and-the-van-t-hoff-slope.md)
- [Protein stability curve with constant heat-capacity change](protein-stability-curve.md)

## Proof sketch

Differentiating $\Theta_U(T)\Delta H^\circ(T)$ by the product rule and using $d\Delta H^\circ/dT = \Delta C_p$ gives $C_p(T) = \Delta H^\circ(T)\,d\Theta_U/dT + \Theta_U(T)\Delta C_p$. By part 2 of the [protein stability curve with constant heat-capacity change](protein-stability-curve.md), $d\ln K_{NU}/dT = \Delta H^\circ(T)/(R T^2)$, and differentiating $\Theta_U = K_{NU}/(1 + K_{NU})$ gives $d\Theta_U/dT = \Theta_U(1 - \Theta_U)\Delta H^\circ(T)/(R T^2)$; substituting yields the closed form for $C_p(T)$, and the fundamental theorem of calculus on $[T_1, T_2]$ yields the window integral, proving part 1. Setting $\Delta C_p = 0$ gives part 2.

## Sources

- J. Seelig and A. Seelig, "Protein unfolding—thermodynamic perspectives and unfolding models", *International Journal of Molecular Sciences* 24(6) (2023), 5457, <https://doi.org/10.3390/ijms24065457> (PMC10049513): section "2.1. Differential Scanning Calorimetry (DSC). Model-Independent Thermodynamic Analysis of Protein Unfolding Experiments", Eqs. (1)–(3) (DSC enthalpy integral); section "2.2.1. Chemical Equilibrium Two-State Models", Eqs. (5), (11), and (12) (van 't Hoff equation, $\Theta_U$, and excess heat capacity $C_p(T) = \partial(\Theta_U \Delta H_{NU})/\partial T$).
- P. Masson and S. Lushchekina, "Conformational stability and denaturation processes of proteins investigated by electrophoresis under extreme conditions", *Molecules* 27(20) (2022), 6861, <https://doi.org/10.3390/molecules27206861> (PMC9610776): section "6.1. Experimental Techniques", Eq. (18) (temperature-dependent van 't Hoff equation $\partial\ln K_U/\partial(1/T) = -\Delta H_U/R$).
