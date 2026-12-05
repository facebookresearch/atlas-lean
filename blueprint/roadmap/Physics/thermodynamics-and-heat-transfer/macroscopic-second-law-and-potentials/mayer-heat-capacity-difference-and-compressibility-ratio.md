# Mayer heat-capacity difference and compressibility-ratio identities

For any $C^2$ simple compressible fluid with $T, V, \kappa_T > 0$, Maxwell's relations yield Mayer's exact identity $C_P - C_V = \frac{T V \alpha_P^2}{\kappa_T}$ (giving $nR$ for an ideal gas) and the universal ratio identity $C_P/C_V = \kappa_T/\kappa_S$ whenever $C_V, \kappa_S > 0$.

**Theorem.** Consider a $C^2$ simple compressible system at fixed $N > 0$ in a stable state with $T > 0$, $V > 0$, and strictly positive isothermal compressibility $\kappa_T = -\frac{1}{V}(\partial V/\partial P)_T > 0$, isobaric thermal expansivity $\alpha_P = \frac{1}{V}(\partial V/\partial T)_P$, isentropic compressibility $\kappa_S = -\frac{1}{V}(\partial V/\partial P)_S$, and heat capacities $C_V = T(\partial S/\partial T)_V$ and $C_P = T(\partial S/\partial T)_P$.

**1. General Mayer heat-capacity difference.**

$$
C_P - C_V = -T\frac{(\partial P/\partial T)_V^2}{(\partial P/\partial V)_T} = \frac{T V \alpha_P^2}{\kappa_T} \ge 0.
$$

For an ideal gas ($PV = nRT$ with $n, R > 0$), $\alpha_P = 1/T$ and $\kappa_T = 1/P$, giving Mayer's classical law $C_P - C_V = nR$.

**2. Compressibility-ratio identity.** Whenever $C_V > 0$ and $\kappa_S > 0$, the ratio of constant-pressure to constant-volume heat capacities equals the ratio of isothermal to adiabatic compressibilities:

$$
\frac{C_P}{C_V} = \frac{\kappa_T}{\kappa_S}, \qquad \kappa_T - \kappa_S = \frac{T V \alpha_P^2}{C_P} \ge 0.
$$

## Context

Exact thermodynamic identities linking thermal response ($C_P, C_V$) to mechanical response ($\kappa_T, \kappa_S, \alpha_P$), valid for any real fluid or isotropic solid without assuming an ideal-gas equation of state.

## Depends on

- [Maxwell relations for a simple compressible thermodynamic system](maxwell-relations-from-thermodynamic-potentials.md)
- [Convexity, concavity and thermodynamic stability inequalities](thermodynamic-potential-convexity-and-stability.md)
- [Mayer's relation Cp − Cv = nR](../../../Chemistry/chemical-thermodynamics/first-law-of-thermodynamics-for-the-ideal-gas/heat-capacity-difference.md)

## Proof depends on

- [Maxwell relations for a simple compressible thermodynamic system](maxwell-relations-from-thermodynamic-potentials.md)

## Expansion

Write $S = S(T, V(T, P))$ and differentiate at constant $P$: $C_P - C_V = T(\partial S/\partial V)_T(\partial V/\partial T)_P$. Replace $(\partial S/\partial V)_T = (\partial P/\partial T)_V$ by the third Maxwell relation, and apply the cyclic identity $(\partial P/\partial T)_V = \alpha_P/\kappa_T$ to obtain $C_P - C_V = TV\alpha_P^2/\kappa_T$. For the ratio identity, manipulate Jacobians:

$$
\frac{C_P}{C_V} = \frac{\partial(S, P)/\partial(T, P)}{\partial(S, V)/\partial(T, V)} = \frac{\partial(S, P)}{\partial(S, V)}\cdot\frac{\partial(T, V)}{\partial(T, P)} = \frac{(\partial V/\partial P)_T}{(\partial V/\partial P)_S} = \frac{\kappa_T}{\kappa_S}.
$$

## Sources

- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Chapter 7, Section 7.3, Eqs. (7.22)–(7.27), [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
- L. D. Landau and E. M. Lifshitz, *Statistical Physics, Part 1*, 3rd ed. (Pergamon, 1980), Section 16, Eqs. (16.9)–(16.12).
