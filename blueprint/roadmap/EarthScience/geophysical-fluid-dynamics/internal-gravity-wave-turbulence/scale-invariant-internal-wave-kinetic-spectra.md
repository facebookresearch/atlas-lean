# Scale-invariant stationary spectra of the internal-wave kinetic equation

For the non-rotating hydrostatic internal-wave kinetic equation evaluated on bi-homogeneous power-law spectra $n(k_h, k_z) = C k_h^{-a} |k_z|^{-b}$, the collision integral converges simultaneously in the infrared and ultraviolet limits exclusively on the open line segment $b = 0$, $7/2 < a < 4$.

**Theorem (Lvov–Polzin–Tabak–Yokoyama).** Consider the non-rotating hydrostatic internal-wave kinetic equation ($\omega(k_h, k_z) = N k_h / |k_z|$ with canonical isopycnal Boussinesq three-wave matrix element) evaluated on an axially symmetric power-law wave-action spectrum $n(k_h, k_z) = C k_h^{-a} |k_z|^{-b}$ ($C > 0$, $(a, b) \in \mathbb{R}^2$).

1. **Infrared convergence domain ($k_{1,h}, k_{2,h} \to 0$):** The scale-invariant collision integral converges at the infrared boundary if and only if $(a, b)$ satisfies one of: $a + b/2 < 7/2$ with $|b| < 3$; $a < 4$ with $b = 0$; $a < 7/2$ with $b = 1$; $a + b < 5$ with $b > 3$; or $a < 5$ with $b < -3$.
2. **Ultraviolet convergence domain ($k_{1,h}, k_{2,h} \to \infty$):** The collision integral converges at the ultraviolet boundary if and only if $(a, b)$ satisfies one of: $a + b/2 > 4$ with $|b| < 2$; $a > 7/2$ with $b = 0$; $a > 3$ with $b > 2$; or $a + b > 3$ with $b < -2$.
3. **Unique convergence segment:** The infrared and ultraviolet convergence domains intersect solely along the open line segment

$$
\frac{7}{2} < a < 4, \qquad b = 0,
$$

where the $b(b - 1)$ prefactor of the leading induced-diffusion divergence vanishes. In particular, the Pelinovsky–Raevsky / Lvov–Tabak exact Zakharov-transformation exponent $(a, b) = (7/2, 1/2)$ lies outside the convergence segment (diverging at both ends), while the Garrett–Munk scaling $(4, 0)$ sits at its infrared endpoint.

## Remarks

Numerical evaluation of the convergent collision integral along the segment $b = 0$, $7/2 < a < 4$ in Lvov, Polzin, Tabak, and Yokoyama (2010, Section 4) identifies a sign change and a numerical stationary zero near $a \approx 3.69$.

## Depends on

- [Garrett–Munk oceanic internal-wave spectrum](garrett-munk-oceanic-internal-wave-spectrum.md)
- [Zakharov conformal transformation of scale-invariant collision integrals](../../../Physics/waves-and-acoustics/weak-wave-turbulence/zakharov-transformation-for-scale-invariant-collision-integrals.md)

## Proof depends on

- [Garrett–Munk oceanic internal-wave spectrum](garrett-munk-oceanic-internal-wave-spectrum.md)
- [Zakharov conformal transformation of scale-invariant collision integrals](../../../Physics/waves-and-acoustics/weak-wave-turbulence/zakharov-transformation-for-scale-invariant-collision-integrals.md)

## Expansion

A complete expansion splits this node into: (1) canonical isopycnal coordinates and the explicit bi-homogeneous three-wave matrix element $V^k_{12}$ for the hydrostatic Boussinesq system; (2) reduction of the azimuthally integrated kinetic equation to the scale-invariant integral $C(a, b)$ over the kinematic resonance box; (3) rigorous asymptotic expansion of the integrand near the infrared and ultraviolet induced-diffusion, elastic-scattering, and PSI corners deriving Eqs. (33a)–(33e) and (34a)–(34d) and proving the unique intersection $b = 0$, $7/2 < a < 4$; and (4) sign-change / existence analysis of a stationary zero on $(7/2, 4) \times \{0\}$.

## Sources

- Y. V. Lvov, K. L. Polzin, E. G. Tabak, and N. Yokoyama, *Oceanic internal-wave field: Theory of scale-invariant spectra*, J. Phys. Oceanogr. 40(12) (2010), 2605–2623, Sections 3–4, Eqs. (33)–(35), [DOI:10.1175/2010jpo4132.1](https://doi.org/10.1175/2010jpo4132.1).
- P. Müller, G. Holloway, F. Henyey, and N. Pomphrey, *Nonlinear interactions among internal gravity waves*, Rev. Geophys. 24(3) (1986), 493–536, Section 5, [DOI:10.1029/rg024i003p00493](https://doi.org/10.1029/rg024i003p00493).
