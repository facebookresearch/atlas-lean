# Zusman Adiabatic–Nonadiabatic Electron-Transfer Crossover

For symmetric electron transfer in an overdamped polar solvent, the coupled diffusion equations with a local golden-rule crossing give the rate $k=k_{\mathrm{NA}}/(1+\kappa_A)$ at high activation, with adiabaticity parameter $\kappa_A=4\pi V^2\tau_L/(\hbar\lambda)$.

Let $X\in\mathbb{R}$ be a dimensionless solvent coordinate, $\lambda>0$ the reorganization energy, $\beta=1/(k_BT)>0$ and $\tau_L>0$ the longitudinal relaxation time. The diabatic free energies are $G_1(X)=\lambda X^2$ and $G_2(X)=\lambda(X-1)^2$ (reaction free energy zero), crossing at $X^\ddagger=\tfrac12$ with gap slope $|G_2'-G_1'|=2\lambda$. Let $V>0$ be the diabatic coupling. The populations $P_1,P_2$ obey

$$
\partial_tP_j=\mathcal{L}_jP_j\mp\kappa\,\delta(X-X^\ddagger)\,(P_1-P_2),\qquad \kappa=\frac{2\pi V^2}{\hbar\cdot 2\lambda},
$$

with the upper sign for $j=1$, where $\mathcal{L}_jP=\tau_L^{-1}\partial_X\big((X-X_j)P+(2\beta\lambda)^{-1}\partial_XP\big)$, $X_1=0$, $X_2=1$. Define the nonadiabatic (Marcus) rate

$$
k_{\mathrm{NA}}=\frac{V^2}{\hbar}\sqrt{\frac{\pi}{\lambda k_BT}}\;e^{-\beta\lambda/4}.
$$

**Statement.** Let $\Lambda$ be the smallest nonzero eigenvalue of the coupled generator (the relaxation rate of the population difference) and $k=\Lambda/2$ the forward rate. Then, as $\beta\lambda\to\infty$ with $\kappa_A=4\pi V^2\tau_L/(\hbar\lambda)$ held fixed,

$$
k=\frac{k_{\mathrm{NA}}}{1+\kappa_A}\,\big(1+o(1)\big).
$$

Consequently $k\sim k_{\mathrm{NA}}\propto V^2$ when $\kappa_A\to 0$, and $k\sim k_{\mathrm{NA}}/\kappa_A=\frac{1}{4\tau_L}\sqrt{\beta\lambda/\pi}\,e^{-\beta\lambda/4}$, independent of $V$, when $\kappa_A\to\infty$.

## Context

Zusman's analysis shows how solvent dynamics limit electron-transfer rates: weak coupling gives the golden-rule Marcus rate, while strong coupling gives a solvent-controlled rate set by the dielectric relaxation time.

## Depends on

- [Sumi–Marcus Two-Dimensional Solvent-Controlled ET Rate](sumi-marcus-two-dimensional-et-rate.md)

## Proof depends on

None.

## Expansion

In the quasi-stationary regime the flux through the crossing is $J=\kappa(P_1-P_2)(X^\ddagger)$, and solving the one-dimensional steady diffusion problems on each surface expresses the depletion of $P_1$ and the build-up of $P_2$ at $X^\ddagger$ through the mean first-passage times $T_1$ and $T_2$ from each well to $X^\ddagger$. This gives the series-resistance law $k^{-1}=k_{\mathrm{NA}}^{-1}+T_1+T_2$, where $k_{\mathrm{NA}}=\kappa p_{\mathrm{eq}}(X^\ddagger)$. Laplace asymptotics of the Ornstein–Uhlenbeck first-passage time give $T_1=T_2\sim 2\tau_L\sqrt{\pi/(\beta\lambda)}\,e^{\beta\lambda/4}$, so $k_{\mathrm{NA}}(T_1+T_2)\to\kappa_A$. Prerequisites include the spectral theory of coupled Ornstein–Uhlenbeck generators with a point interaction, the identification of the smallest nonzero eigenvalue with the inverse mean first-passage time at high barrier, and Laplace asymptotics; for nonzero reaction free energy the adiabaticity parameter acquires a factor $\lambda^2/(\lambda^2-(\Delta G^\circ)^2)$.

## Sources

- [L. D. Zusman, Outer-sphere electron transfer in polar solvents, Chem. Phys. 49 (1980) 295–304](https://doi.org/10.1016/0301-0104%2880%2985267-0)
