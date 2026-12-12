# Morita-Hiroike Variational Principle for the HNC Closure

The hypernetted-chain closure $g=\exp(-\beta\phi+h-c)$ is exactly the stationarity condition of an explicit free-energy functional of $h$; its stationary value is energy-route consistent, and the HNC excess chemical potential has a closed form in $h$ and $c$.

Let $\rho>0$, $\beta>0$, and let $\phi$ be a radial pair potential on $\mathbb{R}^3$. For radial $h\in L^1\cap L^2(\mathbb{R}^3)$ with $g=1+h>0$ almost everywhere, $\beta\phi\,g\in L^1$, $g\ln g-g+1\in L^1$ and $1+\rho\hat h(k)>0$ for all $k$, define $c$ through the Ornstein-Zernike relation $\hat c=\hat h/(1+\rho\hat h)$ and the functional

$$
\frac{\beta\mathcal F[h]}{V}=\frac{\rho^2}{2}\int\Bigl(g\ln g-g+1+\beta\phi\,g-\frac{h^2}{2}\Bigr)d\mathbf r+\frac{1}{2}\int\frac{d\mathbf k}{(2\pi)^3}\Bigl(\rho\hat h(k)-\ln\bigl(1+\rho\hat h(k)\bigr)\Bigr).
$$

**Theorem.** (i) Its first variation is

$$
\frac{\delta}{\delta h(\mathbf r)}\frac{\beta\mathcal F}{V}=\frac{\rho^2}{2}\bigl(\ln g(\mathbf r)+\beta\phi(\mathbf r)-h(\mathbf r)+c(\mathbf r)\bigr),
$$

so $h$ is stationary if and only if $h$ and $c$ satisfy the HNC closure $g=\exp(-\beta\phi+h-c)$.

(ii) If $h_\lambda$ is a stationary point for the potential $\lambda\phi$ depending differentiably on $\lambda\in[0,1]$, then $\frac{d}{d\lambda}\beta\mathcal F[h_\lambda]/V=\frac{\rho^2}{2}\int\beta\phi\,g_\lambda\,d\mathbf r$, so the stationary value is the HNC excess free energy by the energy route; to second order in $\rho$ it equals $\rho^2B_2$ with $B_2=-\tfrac12\int(e^{-\beta\phi}-1)\,d\mathbf r$.

(iii) The corresponding HNC excess chemical potential is

$$
\beta\mu_{\mathrm{ex}}=\rho\int_{\mathbb{R}^3}\Bigl(\frac{h(\mathbf r)^2}{2}-c(\mathbf r)-\frac{h(\mathbf r)c(\mathbf r)}{2}\Bigr)d\mathbf r .
$$

## Context

The variational form explains why the HNC closure has a closed-form chemical potential and is used to compute solvation free energies, for example in reference interaction site models and three-dimensional integral-equation solvation. It shows that HNC is the free-energy-consistent resummation of a definite class of Mayer diagrams.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i), vary $h$ pointwise in the real-space term and use $\delta\hat h(k)/\delta h(\mathbf r)=e^{-i\mathbf k\cdot\mathbf r}$ in the Fourier term, where the derivative of $\rho x-\ln(1+\rho x)$ is $\rho^2x/(1+\rho x)$, which is $\rho^2\hat c$ after inversion. Part (ii) follows from stationarity, since only the explicit dependence on $\phi$ survives. Part (iii) follows by differentiating the stationary free energy with respect to $\rho$ (or by a charging of one particle) and simplifying with the closure and the Ornstein-Zernike relation. Prerequisites include Frechet differentiability of the functional on a suitable open subset of $L^1\cap L^2$, Plancherel on radial functions, and differentiable dependence of stationary points on parameters.

## Sources

- [T. Morita and K. Hiroike, A new approach to the theory of classical fluids. I, Prog. Theor. Phys. 23 (1960) 1003-1027](https://doi.org/10.1143/PTP.23.1003)
