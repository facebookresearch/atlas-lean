# Gibbs–Helmholtz thermodynamic potential identities

For a differentiable thermodynamic system at temperature $T > 0$, combining $G = H - TS$ with $(\partial G/\partial T)_{P,N} = -S$ yields the Gibbs–Helmholtz identity $(\partial(G/T)/\partial T)_{P,N} = -H/T^2$, and analogously $(\partial(F/T)/\partial T)_{V,N} = -U/T^2$.

**Theorem (Gibbs–Helmholtz).** Consider a simple thermodynamic system at temperature $T > 0$ and fixed composition $N > 0$ with differentiable Legendre potentials $F(T, V, N) = U - TS$ and $G(T, P, N) = H - TS$ satisfying $(\partial F/\partial T)_{V,N} = -S$ and $(\partial G/\partial T)_{P,N} = -S$.

**1. Gibbs–Helmholtz equations.** For every $T > 0$:

$$
\left(\frac{\partial (G/T)}{\partial T}\right)_{P,N} = -\frac{H}{T^2}, \qquad \left(\frac{\partial (F/T)}{\partial T}\right)_{V,N} = -\frac{U}{T^2}.
$$

Equivalently, in terms of inverse temperature $\beta = 1/T > 0$, $\big(\partial(\beta G)/\partial\beta\big)_{P,N} = H$ and $\big(\partial(\beta F)/\partial\beta\big)_{V,N} = U$.

**2. Isothermal change form.** For any transformation or reaction between two equilibrium states $A$ and $B$ at the same $(T, P)$ with $\Delta G = G_B - G_A$ and $\Delta H = H_B - H_A$,

$$
\left(\frac{\partial (\Delta G / T)}{\partial T}\right)_P = -\frac{\Delta H}{T^2},
$$

which integrates across $[T_1, T_2] \subset (0, \infty)$ to determine $\Delta G(T_2)/T_2 - \Delta G(T_1)/T_1$ directly from calorimetric enthalpy measurements:

$$
\frac{\Delta G(T_2)}{T_2} - \frac{\Delta G(T_1)}{T_1} = -\int_{T_1}^{T_2} \frac{\Delta H(T)}{T^2}\,dT.
$$

## Context

Connects free energies directly to calorimetric internal energy and enthalpy, forming the macroscopic foundation of the van 't Hoff equation for equilibrium constants and the canonical statistical-mechanics identity $\partial_\beta(\beta F) = U$.

## Depends on

- [Legendre-transform thermodynamic potentials: Helmholtz energy, enthalpy and Gibbs energy](../macroscopic-second-law-and-potentials/legendre-thermodynamic-potentials-helmholtz-enthalpy-gibbs.md)

## Proof depends on

- [Legendre-transform thermodynamic potentials: Helmholtz energy, enthalpy and Gibbs energy](../macroscopic-second-law-and-potentials/legendre-thermodynamic-potentials-helmholtz-enthalpy-gibbs.md)

## Expansion

Apply the quotient rule at fixed $(P, N)$ with $T > 0$:

$$
\left(\frac{\partial (G/T)}{\partial T}\right)_{P,N} = \frac{T(\partial G/\partial T)_{P,N} - G}{T^2} = \frac{-TS - (H - TS)}{T^2} = -\frac{H}{T^2}.
$$

The identical computation on $F = U - TS$ yields $(\partial(F/T)/\partial T)_{V,N} = -U/T^2$, and subtracting between states $B$ and $A$ gives the $\Delta G$ form.

## Sources

- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Section 5.3, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
- E. Fermi, *Thermodynamics* (Prentice-Hall, 1937; Dover, 1956), Chapter 5, pp. 86–89.
- C. J. Adkins, *Equilibrium Thermodynamics*, 3rd ed. (Cambridge University Press, 1983), Section 7.5, [doi.org](https://doi.org/10.1017/CBO9781139167703).
