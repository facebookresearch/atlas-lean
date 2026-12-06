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

- [Overdamped Smoluchowski equation in a periodic potential](overdamped-smoluchowski-equation-in-periodic-potential.md)
- [Zero steady current at thermal equilibrium](zero-current-at-thermal-equilibrium.md)

## Proof depends on

- [Overdamped Smoluchowski equation in a periodic potential](overdamped-smoluchowski-equation-in-periodic-potential.md)
- [Zero steady current at thermal equilibrium](zero-current-at-thermal-equilibrium.md)

## Expansion

Decompose into four self-contained sub-results:

1. Existence, positivity, and uniqueness of the smooth $L$-periodic stationary pair $(P_1^*, P_2^*)$ via Krein–Rutman / Lax–Milgram elliptic theory for coupled weakly coercive periodic operators.
2. Exact average-force identity $J = -(L\gamma)^{-1} \int_0^L U_1'(x) P_1^*(x)\,dx$ obtained by integrating $J_1 + J_2$ over one period $[0, L]$ and using periodicity of $P_1^* + P_2^*$.
3. Proof that reflection symmetry $U_1(x_0 - x) = U_1(x_0 + x)$ forces $J = 0$.
4. Regular Fourier perturbation expansion in $V_0$ for $U_1(x) = V_0[\sin(2\pi x/L) + a\sin(4\pi x/L)]$ showing the $O(V_0)$ and $O(V_0^2)$ terms of the total current $J$ vanish and computing the explicit nonzero cubic coefficient $C(a, \omega_{12}, \omega_{21}, D, L) \ne 0$, giving $J \ne 0$ for $0 < V_0 < V_*$.

## Sources

- F. Jülicher, A. Ajdari, and J. Prost, "Modeling molecular motors", *Reviews of Modern Physics* 69(4) (1997), 1269–1282, Sec. III.A. <https://doi.org/10.1103/RevModPhys.69.1269>
- D. Kinderlehrer and M. Kowalczyk, "Diffusion-Mediated Transport and the Flashing Ratchet", *Archive for Rational Mechanics and Analysis* 161(2) (2002), 149–179, Secs. 2–5. <https://doi.org/10.1007/s002050100173>
- P. Reimann, "Brownian motors: noisy transport far from equilibrium", *Physics Reports* 361(2–4) (2002), 57–265, Sec. 4.1. <https://doi.org/10.1016/S0370-1573(01)00081-3>
