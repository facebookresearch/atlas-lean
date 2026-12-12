# Mel'nikov–Meshkov Energy-Loss Depopulation Formula

For Langevin escape from a metastable well at arbitrary Markovian damping, the rate equals Kramers' spatial-diffusion rate times a depopulation factor $A(\Delta)$ that depends only on the reduced energy loss per oscillation $\Delta=\gamma I(E_b)/k_BT$, bridging the weak- and strong-friction limits.

Consider the unit-mass Langevin dynamics $dx_t=v_t\,dt$, $dv_t=-U'(x_t)\,dt-\gamma v_t\,dt+\sqrt{2\gamma k_BT}\,dW_t$ with friction rate $\gamma>0$, temperature $T>0$ and standard Brownian motion $W$, where $U\in C^3(\mathbb{R})$ has a nondegenerate metastable minimum at $x_a$ with $U(x_a)=0$ and $U''(x_a)=\omega_a^2>0$, a nondegenerate barrier top at $x_b>x_a$ with $U(x_b)=E_b>0$ and $U''(x_b)=-\omega_b^2 < 0$, $U' < 0$ on $(-\infty,x_a)$, $U'>0$ on $(x_a,x_b)$, and $U(x)\to+\infty$ as $x\to-\infty$. Let $I(E_b)=\oint v\,dx$ be the action of the separatrix loop of $H=v^2/2+U(x)$ at energy $E_b$ in the well, let $\Delta=\gamma I(E_b)/(k_BT)$, and let

$$
k_{\mathrm{K}}=\frac{\omega_a}{2\pi\omega_b}\Bigl(\sqrt{\frac{\gamma^2}{4}+\omega_b^2}-\frac{\gamma}{2}\Bigr)e^{-E_b/(k_BT)}
$$

be Kramers' moderate-to-strong friction rate. Define

$$
A(\Delta)=\exp\Bigl[\frac{1}{2\pi}\int_{-\infty}^{\infty}\ln\Bigl(1-e^{-\Delta(y^2+1/4)}\Bigr)\,\frac{dy}{y^2+1/4}\Bigr]=\exp\Bigl[\frac{1}{\pi}\int_{0}^{\infty}\ln\Bigl(1-e^{-\Delta(y^2+1/4)}\Bigr)\,\frac{dy}{y^2+1/4}\Bigr].
$$

Theorem (Mel'nikov–Meshkov, to leading order as $E_b/(k_BT)\to\infty$, in the regime where the energy loss per oscillation is small compared with $E_b$ while $\Delta$ is arbitrary).

1. The escape rate is $k=A(\Delta)\,k_{\mathrm{K}}$.
2. For all $\Delta>0$, $0 < A(\Delta) < 1$, and $A$ is strictly increasing in $\Delta$.
3. $A(\Delta)=\Delta\,(1+o(1))$ as $\Delta\to 0$, so that for small $\gamma$ (where the Kramers factor tends to 1) the rate reduces to the energy-diffusion rate $\gamma\frac{I(E_b)}{k_BT}\frac{\omega_a}{2\pi}e^{-E_b/(k_BT)}$.
4. $A(\Delta)\to 1$ as $\Delta\to\infty$, so that at large damping the rate reduces to $k_{\mathrm{K}}$.

## Context

Mel'nikov and Meshkov gave the first closed-form solution of the Kramers turnover problem for white-noise friction, showing that the full damping dependence of the rate is captured by a single universal function of the energy lost per oscillation. Their Wiener–Hopf method was later extended to memory friction by Pollak, Grabert and Hänggi.

## Depends on

- [Kramers Underdamped Energy-Diffusion Escape Rate](kramers-energy-diffusion-rate.md)
- [Kramers Moderate-to-Strong Friction Transmission Coefficient](kramers-moderate-friction-rate.md)

## Proof depends on

- [Kramers Underdamped Energy-Diffusion Escape Rate](kramers-energy-diffusion-rate.md)
- [Kramers Moderate-to-Strong Friction Transmission Coefficient](kramers-moderate-friction-rate.md)

## Expansion

Near the barrier energy the energy changes over one oscillation by a Gaussian increment with mean $-\gamma I(E_b)$ and variance $2k_BT\gamma I(E_b)$, so the distribution of energies of particles approaching the barrier satisfies a Wiener–Hopf integral equation on the half line below $E_b$ with absorption above; factorizing the Fourier symbol $1-e^{-\Delta(y^2+1/4)}$ gives the escape probability per attempt and hence $A(\Delta)$, and matching to the Kramers barrier-region solution supplies the factor $k_{\mathrm{K}}$. Item 2 holds because the integrand is negative and increasing in $\Delta$. Item 3 follows from $\ln(1-e^{-u})=\ln u+O(u)$ as $u\to 0$, dominated convergence away from $|y|\gtrsim\Delta^{-1/2}$, and the identity $\int_{-\infty}^{\infty}\ln(y^2+\tfrac14)\,\frac{dy}{y^2+1/4}=0$; item 4 follows by dominated convergence. Prerequisites are the Gaussian energy-loss kernel from averaging along the separatrix, Wiener–Hopf factorization for half-line convolution equations, the integral $\int_{-\infty}^{\infty}\ln(y^2+c^2)\,\frac{dy}{y^2+c^2}=\frac{2\pi}{c}\ln(2c)$, and dominated convergence.

## Sources

- V. I. Mel'nikov and S. V. Meshkov, Theory of activated rate processes: Exact solution of the Kramers problem, J. Chem. Phys. 85 (1986) 1018–1027. [doi:10.1063/1.451844](https://doi.org/10.1063/1.451844)
