# Directed transport in the two-state flashing Brownian ratchet

Switching an overdamped Brownian particle at constant positive rates between a smooth $L$-periodic potential $U_1$ and a flat potential breaks detailed balance; the steady current vanishes when $U_1$ is reflection-symmetric, but in the weak-potential regime of an asymmetric biharmonic potential it is strictly nonzero at order $V_0^3$ with zero load.

**Setting.** Consider a particle switching between two internal chemical states $i \in \{1, 2\}$ with constant positive transition rates $\omega_{12}, \omega_{21} > 0$, common diffusivity $D = k_B T / \gamma > 0$, zero external load ($F = 0$), a smooth $L$-periodic potential $U_1 \in C^2(\mathbb{R} / L\mathbb{Z})$, and a flat potential $U_2 \equiv 0$. The $L$-periodic state densities $P_1, P_2 \ge 0$ with $\int_0^L (P_1 + P_2)\,dx = 1$ obey the coupled Fokker–Planck system

$$\partial_t P_1 = -\partial_x J_1 - \omega_{12} P_1 + \omega_{21} P_2, \qquad \partial_t P_2 = -\partial_x J_2 + \omega_{12} P_1 - \omega_{21} P_2,$$

where $J_i = -\gamma^{-1} U_i'(x) P_i - D\,\partial_x P_i$. At stationarity, the total current $J = J_1(x) + J_2(x)$ is independent of $x$.

**Theorem (Flashing-ratchet transport).** For every $U_1 \in C^2(\mathbb{R} / L\mathbb{Z})$ and $\omega_{12}, \omega_{21}, D > 0$:

1. **Existence and uniqueness:** The coupled system admits a unique smooth normalized $L$-periodic stationary pair $(P_1^*, P_2^*)$ with constant total current $J$.
2. **Average-force identity:** Integrating $J_1 + J_2 = J$ over $[0, L]$ yields

$$J = -\frac{1}{L \gamma} \int_0^L U_1'(x)\, P_1^*(x)\, dx.$$

3. **Symmetry obstruction:** If $U_1$ has a center of reflection symmetry ($U_1(x_0 - x) = U_1(x_0 + x)$ for some $x_0 \in \mathbb{R}$ and all $x$), then $J = 0$.
4. **Weak-potential biharmonic transport:** For the smooth asymmetric biharmonic potential $U_1(x) = V_0 [\sin(2\pi x / L) + a \sin(4\pi x / L)]$ with $a \ne 0$, the stationary current obeys $J = C(a, \omega_{12}, \omega_{21}, D, L)\, V_0^3 + O(V_0^4)$ as $V_0 \to 0$ with $C(a, \omega_{12}, \omega_{21}, D, L) \ne 0$; hence there exists $V_* > 0$ such that $J \ne 0$ for every $0 < V_0 < V_*$ despite $F = 0$.

## Depends on

- [Stationary pair for a two-state flashing ratchet](flashing-ratchet-stationary-pair.md)
- [Biharmonic ratchet profile](biharmonic-ratchet-profile.md) for $U_1(x)=V_0 h_a(2\pi x/L)$ in part 4.

## Proof depends on

- [Positive stationary pair on the unit cell](flashing-ratchet-positive-cell-pair.md) for the smooth unit-cell problem in part 1.
- [Total current and mean force in a flashing ratchet](flashing-ratchet-average-force.md) for constancy of the total current and part 2.
- [Reflection symmetry rules out a flashing-ratchet current](flashing-ratchet-reflection-symmetry.md) for part 3, given uniqueness in part 1.
- [Coefficient identity for a periodic function](../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-on-eq-of-has-deriv-at.md) for the nonzero modes of the spatial derivatives in part 4.
- [Fourier coefficients of the lifted periodic function](../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-lift-periodic-continuous-m.md) to use the same coefficients on the circle.
- [Multiplication by a character shifts Fourier coefficients](../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-products-on-the-circle/fourier-coeff-modulate.md) for the force times the state-1 density.
- [Remainder in the expansion of an inverse](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/inverses-as-limits-of-polynomials-in-banach-alge/inverse-expansion-remainder.md) for a perturbative inverse on the nonzero modes.

## Expansion

1. **Stationary pair.** The unit-cell result concerns smooth data and uniqueness among strictly positive pairs. Supply the change of units and strict positivity for every nonnegative normalized solution. The extension to $C^2$ potentials still needs a source, including clarification of the regularity meant by “smooth” in part 1.
2. **Average force.** Apply the total-current identity to the pair from part 1, keeping the joint normalization of the two densities.
3. **Symmetry.** Discharge the uniqueness hypothesis of the reflection result using part 1.
4. **Weak potential.** Fix the zero modes by normalization and switching balance. Justify the inverse expansion for the remaining Fourier modes, including a remainder estimate. A source is still needed for the cancellations at orders one and two, the explicit nonzero cubic coefficient (including its sign and friction convention), the $O(V_0^4)$ error and the resulting nonzero-current interval at fixed positive switching rates. The profile and Fourier identities alone do not settle these claims.

## Related topics

- [Overdamped Smoluchowski equation in a periodic potential](overdamped-smoluchowski-equation-in-periodic-potential.md)
- [Zero steady current at thermal equilibrium](zero-current-at-thermal-equilibrium.md)

## Sources

- F. Jülicher, A. Ajdari, and J. Prost, "Modeling molecular motors", *Reviews of Modern Physics* 69(4) (1997), 1269–1282, Sec. III.A. <https://doi.org/10.1103/RevModPhys.69.1269>
- D. Kinderlehrer and M. Kowalczyk, "Diffusion-Mediated Transport and the Flashing Ratchet", *Archive for Rational Mechanics and Analysis* 161(2) (2002), 149–179, Secs. 2–5. <https://doi.org/10.1007/s002050100173>
- P. Reimann, "Brownian motors: noisy transport far from equilibrium", *Physics Reports* 361(2–4) (2002), 57–265, Sec. 4.1. <https://doi.org/10.1016/S0370-1573(01)00081-3>
