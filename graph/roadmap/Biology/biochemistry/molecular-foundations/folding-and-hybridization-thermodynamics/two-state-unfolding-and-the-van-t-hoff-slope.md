# Two-state unfolding equilibrium and the van 't Hoff slope at the melting temperature

In the constant-enthalpy two-state unfolding model $N \rightleftharpoons U$, the equilibrium constant obeys the van 't Hoff equation $d\ln K_{NU}/dT = \Delta H^\circ/(R T^2)$, a unique positive midpoint $T_m = \Delta H^\circ/\Delta S^\circ$ exists whenever $\Delta S^\circ \neq 0$ and $\Delta H^\circ/\Delta S^\circ > 0$, and the melting-curve slope at $T_m$ is $\Delta H^\circ/(4 R T_m^2)$.

**Setting.** Work in the constant-enthalpy ($\Delta C_p = 0$) specialization of the [two-state unimolecular unfolding equilibrium model](../two-state-unfolding-model/two-state-unfolding-model.md) with gas constant $R > 0$, temperature-independent constants $\Delta H^\circ, \Delta S^\circ \in \mathbb{R}$, $\Delta G^\circ(T) = \Delta H^\circ - T\Delta S^\circ$, $K_{NU}(T) = \exp(-\Delta G^\circ(T)/(R T))$, and $\Theta_U(T) = K_{NU}(T)/(1 + K_{NU}(T))$ for $T > 0$.

**Theorem.**

1. *Van 't Hoff derivatives and integrated ratio.* For every $T > 0$,

    $$
    \frac{d\ln K_{NU}}{dT} = \frac{\Delta H^\circ}{R T^2}, \qquad \frac{d\Theta_U}{dT} = \Theta_U(T)\big(1 - \Theta_U(T)\big)\,\frac{\Delta H^\circ}{R T^2}.
    $$

    Consequently, for any reference temperature $T_{\mathrm{ref}} > 0$ and every $T > 0$,

    $$
    K_{NU}(T) = K_{NU}(T_{\mathrm{ref}})\,\exp\!\left[-\frac{\Delta H^\circ}{R}\left(\frac{1}{T} - \frac{1}{T_{\mathrm{ref}}}\right)\right].
    $$

2. *Midpoint characterization.* A unique melting temperature $T_m > 0$ satisfying $\Theta_U(T_m) = 1/2$ (equivalently $K_{NU}(T_m) = 1$ or $\Delta G^\circ(T_m) = 0$) exists if and only if $\Delta S^\circ \neq 0$ and $\Delta H^\circ/\Delta S^\circ > 0$; when it exists,

    $$
    T_m = \frac{\Delta H^\circ}{\Delta S^\circ}.
    $$

    If $\Delta H^\circ = \Delta S^\circ = 0$, then $\Theta_U(T) = 1/2$ for every $T > 0$; if $\Delta S^\circ = 0 \neq \Delta H^\circ$, or if $\Delta S^\circ \neq 0$ and $\Delta H^\circ/\Delta S^\circ \le 0$, then $\Theta_U(T) \neq 1/2$ for every $T > 0$.

3. *Midpoint-referenced equilibrium and slope.* When a unique midpoint $T_m = \Delta H^\circ/\Delta S^\circ > 0$ exists,

    $$
    K_{NU}(T) = \exp\!\left[-\frac{\Delta H^\circ}{R}\left(\frac{1}{T} - \frac{1}{T_m}\right)\right] \quad (T > 0), \qquad \left.\frac{d\Theta_U}{dT}\right|_{T = T_m} = \frac{\Delta H^\circ}{4 R T_m^2}.
    $$

## Depends on

- [Two-state unimolecular unfolding equilibrium model](../two-state-unfolding-model/two-state-unfolding-model.md)
- [Constant heat-capacity change](../two-state-unfolding-model/has-constant-heat-capacity-change.md)
- [Unfolding free energy](../two-state-unfolding-model/free-energy.md)
- [Equilibrium constant](../two-state-unfolding-model/equilibrium-constant.md)
- [Unfolded fraction](../two-state-unfolding-model/unfolded-fraction.md)

## Proof depends on

- [Positivity of the equilibrium constant](../two-state-unfolding-model/equilibrium-constant-pos.md)
- [Constant enthalpy and entropy for zero heat-capacity change](../two-state-unfolding-model/enthalpy-entropy-constant-of-zero.md)

## Proof sketch

Since $\ln K_{NU}(T) = -\Delta H^\circ/(R T) + \Delta S^\circ / R$, differentiating in $T > 0$ yields $d\ln K_{NU}/dT = \Delta H^\circ/(R T^2)$. By the chain rule, $d\Theta_U/dK_{NU} = (1 + K_{NU})^{-2}$ and $dK_{NU}/dT = K_{NU}\,d\ln K_{NU}/dT$, giving $d\Theta_U/dT = \Theta_U(1 - \Theta_U)\Delta H^\circ/(R T^2)$. Subtracting $\ln K_{NU}(T_{\mathrm{ref}})$ from $\ln K_{NU}(T)$ and exponentiating gives the integrated ratio, proving part 1. Since $K_{NU} \mapsto K_{NU}/(1 + K_{NU})$ equals $1/2$ iff $K_{NU} = 1$, and $K_{NU}(T) = 1$ holds iff $\Delta G^\circ(T) = 0$ (i.e. $\Delta H^\circ = T\Delta S^\circ$), solving this linear equation on $T > 0$ gives part 2. Substituting $T_{\mathrm{ref}} = T_m$ (where $K_{NU}(T_m) = 1$ and $\Theta_U(T_m) = 1/2$) into part 1 yields part 3.

## Sources

- J. Seelig and A. Seelig, "Protein unfolding—thermodynamic perspectives and unfolding models", *International Journal of Molecular Sciences* 24(6) (2023), 5457, <https://doi.org/10.3390/ijms24065457> (PMC10049513): section "2.2.1. Chemical Equilibrium Two-State Models", Eqs. (4)–(7) and (11) ($K_{NU}$, van 't Hoff differential and integrated equations with $K_{NU}(T_m) = 1$, and $\Theta_U$).
- P. Masson and S. Lushchekina, "Conformational stability and denaturation processes of proteins investigated by electrophoresis under extreme conditions", *Molecules* 27(20) (2022), 6861, <https://doi.org/10.3390/molecules27206861> (PMC9610776): section "6.1. Experimental Techniques", Eqs. (18), (23), and (24) (van 't Hoff relation, $\Delta S_U = \Delta H_U/T_{0.5}$, and $\Delta G_U = \Delta H_U(1 - T/T_{0.5})$).
- A. Tokmakoff, *Concepts in Biophysical Chemistry*, LibreTexts, Section 18.2 "Two-State Thermodynamics" (read at [chem.libretexts.org](https://chem.libretexts.org/Bookshelves/Biological_Chemistry/Concepts_in_Biophysical_Chemistry_%28Tokmakoff%29/05%3A_Cooperativity/18%3A_Cooperativity/18.02%3A_Two-State_Thermodynamics)), van 't Hoff slope display: the midpoint slope $(d\phi_F/dT)_{T=T_m} = \Delta H^0/(4RT_m^2)$, with $K = 1$ at $T_m$ and $\Delta H^0$ independent of temperature, stated for the folded fraction $\phi_F = 1 - \Theta_U$ in the folding direction ($\Delta H^0 = -\Delta H^\circ$).
