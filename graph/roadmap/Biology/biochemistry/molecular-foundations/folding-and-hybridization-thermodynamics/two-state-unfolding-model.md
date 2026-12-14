# Two-state unimolecular unfolding equilibrium model

In the ideal dilute-solution two-state unfolding model $N \rightleftharpoons U$, a macromolecule populates only a native state $N$ and an unfolded state $U$, with equilibrium constant $K_{NU}(T) = e^{-\Delta G^\circ(T)/(R T)}$, unfolded fraction $\Theta_U(T) = K_{NU}(T)/(1 + K_{NU}(T))$, and excess unfolding heat capacity $C_p(T) = \frac{d}{dT}(\Theta_U(T)\Delta H^\circ(T))$.

**Definition.** Fix a positive molar gas constant $R > 0$ (in the same energy units as enthalpy and free energy). In the **two-state unimolecular unfolding model** $N \rightleftharpoons U$ in ideal dilute solution over absolute temperatures $T > 0$, given continuously differentiable standard unfolding enthalpy and entropy functions $\Delta H^\circ, \Delta S^\circ : (0, \infty) \to \mathbb{R}$:

1. *Unfolding free energy, equilibrium constant, and unfolded fraction.* The standard unfolding free energy, unimolecular equilibrium constant, and unfolded fraction are

    $$
    \Delta G^\circ(T) = \Delta H^\circ(T) - T\,\Delta S^\circ(T),
    $$

    $$
    K_{NU}(T) = \frac{[U]}{[N]} = \exp\!\left(-\frac{\Delta G^\circ(T)}{R T}\right) > 0, \qquad \Theta_U(T) = \frac{K_{NU}(T)}{1 + K_{NU}(T)} \in (0, 1).
    $$

2. *Constant-$\Delta C_p$ and constant-enthalpy specializations.* Under the **constant heat-capacity change** modelling assumption, a fixed real constant $\Delta C_p = C_p^U - C_p^N \in \mathbb{R}$ governs the temperature dependence via

    $$
    \frac{d\Delta H^\circ}{dT} = \Delta C_p, \qquad \frac{d\Delta S^\circ}{dT} = \frac{\Delta C_p}{T} \qquad (T > 0).
    $$

    Taking $\Delta C_p = 0$ gives the **constant-enthalpy (van 't Hoff)** specialization, in which $\Delta H^\circ(T)$ and $\Delta S^\circ(T)$ are constant real numbers (with no assumption that a melting midpoint exists).

3. *Native-baseline excess enthalpy and heat capacity.* Taking the native state as the zero-heat-capacity baseline, the excess transition enthalpy and **excess heat capacity** are

    $$
    \Delta H_{\mathrm{ex}}(T) = \Theta_U(T)\,\Delta H^\circ(T), \qquad C_p(T) = \frac{d}{dT}\Big(\Theta_U(T)\,\Delta H^\circ(T)\Big).
    $$

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Two-state unfolding equilibrium and the van 't Hoff slope at the melting temperature](two-state-unfolding-and-the-van-t-hoff-slope.md) derives the van 't Hoff relation, midpoint criterion, and midpoint slope for constant $\Delta H^\circ, \Delta S^\circ$.
- [Protein stability curve with constant heat-capacity change](protein-stability-curve.md) integrates $\Delta H^\circ(T)$, $\Delta S^\circ(T)$, and $\Delta G^\circ(T)$ for constant $\Delta C_p$ from a reference melting temperature $T_m$.
- [Heat capacity of a two-state unfolding transition](two-state-heat-capacity.md) expands $C_p(T)$, its midpoint value, and its temperature-window integrals.

## Sources

- J. Seelig and A. Seelig, "Protein unfolding—thermodynamic perspectives and unfolding models", *International Journal of Molecular Sciences* 24(6) (2023), 5457, <https://doi.org/10.3390/ijms24065457> (PMC10049513): section "2.1. Differential Scanning Calorimetry (DSC). Model-Independent Thermodynamic Analysis of Protein Unfolding Experiments" (native-zero baseline); section "2.2.1. Chemical Equilibrium Two-State Models", Eqs. (4), (7), (9), (11), (12), and (15) ($K_{NU}$, entropy temperature dependence, $\Theta_U$, excess enthalpy $\Delta H_\Theta = \Theta_U \Delta H_{NU}$, and excess heat capacity $C_p(T) = \partial(\Theta_U \Delta H_{NU})/\partial T$).
- P. Masson and S. Lushchekina, "Conformational stability and denaturation processes of proteins investigated by electrophoresis under extreme conditions", *Molecules* 27(20) (2022), 6861, <https://doi.org/10.3390/molecules27206861> (PMC9610776): section "4. Phenomenology of Protein Denaturation", Eqs. (3)–(4) ($N \rightleftharpoons U$ and $K_U = [U]/[N] = e^{-\Delta G_U/(R T)}$); section "6.1. Experimental Techniques", Eqs. (22) (rearranged to $\Delta G_U = \Delta H_U - T\Delta S_U$) and (25) ($\partial\Delta H_U/\partial T = \Delta C_{p,U}$).
