# Pollak–Grabert–Hänggi Unified Kramers Turnover Formula

For a particle coupled bilinearly to a harmonic bath, the escape rate across the whole damping range is $k\simeq\frac{\lambda_r}{\omega_b}\frac{\omega_a}{2\pi}e^{-E_b/k_BT}\,\Upsilon(\Delta)$, where the depopulation factor $\Upsilon$ depends only on the reduced energy loss $\Delta$ of the unstable normal mode.

Consider the system–bath Hamiltonian

$$
H=\frac{p^2}{2}+U(q)+\sum_{j=1}^{n}\Bigl[\frac{p_j^2}{2}+\frac{\omega_j^2}{2}\Bigl(x_j-\frac{c_j}{\omega_j^2}\,q\Bigr)^2\Bigr]
$$

with mass-weighted coordinates, bath frequencies $\omega_j>0$ and couplings $c_j\in\mathbb{R}$, in the continuum limit in which the friction kernel $\zeta(t)=\sum_j(c_j^2/\omega_j^2)\cos(\omega_jt)$ converges to a continuous integrable kernel; the reduced dynamics of $q$ is then a generalized Langevin equation with kernel $\zeta$. The potential of mean force $U$ has a metastable well at $q_a$ with $U(q_a)=0$ and $U''(q_a)=\omega_a^2>0$ and a barrier at $q_b$ with $U(q_b)=E_b>0$ and $U''(q_b)=-\omega_b^2 < 0$. Let $\lambda_r$ be the Grote–Hynes reactive frequency, the largest positive root of $\lambda^2+\lambda\hat\zeta(\lambda)=\omega_b^2$, with $\hat\zeta$ the Laplace transform of $\zeta$. Let $\delta E>0$ be the mean energy lost by the unstable normal mode at the barrier during one traversal of the well along the deterministic orbit at the barrier energy, computed to second order in its coupling to the stable normal modes, and put $\Delta=\delta E/(k_BT)$. Define

$$
\Upsilon(\Delta)=\exp\Bigl[\frac{1}{\pi}\int_{-\infty}^{\infty}\ln\Bigl(1-e^{-\Delta(1+y^2)/4}\Bigr)\,\frac{dy}{1+y^2}\Bigr].
$$

Theorem (within the Pollak–Grabert–Hänggi normal-mode energy-loss treatment, to leading order as $E_b/(k_BT)\to\infty$ with $\delta E\ll E_b$). The escape rate is

$$
k=\frac{\lambda_r}{\omega_b}\,\frac{\omega_a}{2\pi}\,e^{-E_b/(k_BT)}\,\Upsilon(\Delta).
$$

The factor satisfies $0 < \Upsilon(\Delta) < 1$ for all $\Delta>0$, $\Upsilon$ is increasing, $\Upsilon(\Delta)=\Delta\,(1+o(1))$ as $\Delta\to 0$, and $\Upsilon(\Delta)\to 1$ as $\Delta\to\infty$. Hence at weak coupling (where $\lambda_r\to\omega_b$) the formula reduces to the energy-diffusion rate $\Delta\,\frac{\omega_a}{2\pi}e^{-E_b/(k_BT)}$, and at strong damping to the Grote–Hynes rate.

## Context

The turnover problem asks for a single rate expression bridging Kramers' energy-diffusion and spatial-diffusion limits; the PGH formula solves it for arbitrary frequency-dependent friction and is widely used to analyse measured turnovers of isomerization rates with solvent viscosity.

## Depends on

- [Kramers Underdamped Energy-Diffusion Escape Rate](kramers-energy-diffusion-rate.md)
- [Grote–Hynes Non-Markovian Barrier Transmission Theorem](grote-hynes-frequency-dependent-friction-rate.md)

## Proof depends on

- [Kramers Underdamped Energy-Diffusion Escape Rate](kramers-energy-diffusion-rate.md)
- [Grote–Hynes Non-Markovian Barrier Transmission Theorem](grote-hynes-frequency-dependent-friction-rate.md)

## Expansion

The quadratic part of $H$ at the barrier is diagonalized into one unstable mode with frequency $\lambda_r$ and stable modes; the anharmonicity of $U$ couples them, and over one traversal of the well the unstable-mode energy changes by a Gaussian random amount with mean loss $\delta E$ and variance $2k_BT\,\delta E$. The stationary energy distribution near the barrier then satisfies a Wiener–Hopf integral equation on the half line, whose explicit solution by Mel'nikov's factorization gives the depopulation factor $\Upsilon$; combining it with the normal-mode transition-state rate $\frac{\lambda_r}{\omega_b}\frac{\omega_a}{2\pi}e^{-E_b/(k_BT)}$ gives the formula. The stated properties of $\Upsilon$ follow from monotonicity of the integrand in $\Delta$, dominated convergence, and the identity $\int_{-\infty}^{\infty}\ln\bigl((1+y^2)/4\bigr)\,\frac{dy}{1+y^2}=0$. Prerequisites are normal-mode diagonalization of the system–bath Hessian, the Gaussian energy-loss kernel for one traversal, solvability of the Wiener–Hopf equation by factorization, and the continuum limit of the bath.

## Sources

- E. Pollak, H. Grabert and P. Hänggi, Theory of activated rate processes for arbitrary frequency dependent friction: Solution of the turnover problem, J. Chem. Phys. 91 (1989) 4073–4087. [doi:10.1063/1.456837](https://doi.org/10.1063/1.456837)
