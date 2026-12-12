# Hasselmann's four-wave kinetic equation

In the weakly nonlinear, random-phase limit the wave-action spectrum of deep-water surface gravity waves evolves by a four-wave resonant collision integral that conserves action, energy and momentum and transfers energy irreversibly between scales.

## Statement

Let $n(\mathbf k,t)\ge 0$ be the wave-action spectral density of a statistically homogeneous field of deep-water surface gravity waves with wavevector $\mathbf k\in\mathbb{R}^2$ and linear frequency $\omega(\mathbf k)=\sqrt{g|\mathbf k|}$. Write $n_j=n(\mathbf k_j)$, $\omega_j=\omega(\mathbf k_j)$, and let $T_{0123}=T(\mathbf k_0,\mathbf k_1,\mathbf k_2,\mathbf k_3)$ be the real four-wave interaction coefficient of the Zakharov Hamiltonian for free-surface potential flow, symmetric under $0\leftrightarrow 1$, $2\leftrightarrow 3$ and $(01)\leftrightarrow(23)$ on the resonant manifold. Hasselmann's kinetic equation is

$$
\partial_tn_0=4\pi\int|T_{0123}|^2\,\delta(\mathbf k_0+\mathbf k_1-\mathbf k_2-\mathbf k_3)\,\delta(\omega_0+\omega_1-\omega_2-\omega_3)\left(n_1n_2n_3+n_0n_2n_3-n_0n_1n_2-n_0n_1n_3\right)d\mathbf k_1\,d\mathbf k_2\,d\mathbf k_3 .
$$

For sufficiently regular and decaying solutions: (i) the total action $\int n\,d\mathbf k$, energy $\int\omega n\,d\mathbf k$ and momentum $\int\mathbf k\,n\,d\mathbf k$ are conserved; (ii) the entropy $\int\ln n\,d\mathbf k$ is nondecreasing, with equality exactly at the Rayleigh–Jeans equilibria $n=\Theta/(\omega+\mathbf v\cdot\mathbf k+\mu)$; (iii) the isotropic power laws $n\propto|\mathbf k|^{-4}$ (constant downscale energy flux) and $n\propto|\mathbf k|^{-23/6}$ (constant upscale action flux) are stationary Kolmogorov–Zakharov solutions, the former corresponding to a frequency spectrum $E(\omega)\propto\omega^{-4}$.

## Expansion

The equation is derived formally from the free-surface Euler equations by expanding the Zakharov Hamiltonian to quartic order, assuming small wave steepness, random phases and Gaussian statistics, and taking the kinetic limit in which the observation time is long compared with the linear period but short compared with the nonlinear time. Decomposition targets include: (1) deriving the quartic Zakharov Hamiltonian and four-wave interaction kernel $T_{0123}$ with its resonant-manifold symmetries; (2) proving exact conservation of action, energy and momentum and the $H$-theorem for entropy; (3) verifying the stationary Kolmogorov–Zakharov power-law spectra and their convergence/locality; and (4) establishing rigorous kinetic-limit validity from the free-surface Euler equations together with regularity near degenerate resonances.

## Depends on

- [Dispersion relation from surface conditions](../dispersion-of-surface-gravity-waves/dispersion-from-surface-conditions.md)
- [Zakharov–Craig–Sulem Hamiltonian formulation](../../../Physics/free-boundary-water-waves/hamiltonian-and-well-posedness/zakharov-craig-sulem-hamiltonian-formulation.md)

## Proof depends on

- [Zakharov–Craig–Sulem Hamiltonian formulation](../../../Physics/free-boundary-water-waves/hamiltonian-and-well-posedness/zakharov-craig-sulem-hamiltonian-formulation.md)

## Sources

- K. Hasselmann, On the non-linear energy transfer in a gravity-wave spectrum. Part 1. General theory, Journal of Fluid Mechanics 12 (1962).
- V. E. Zakharov, Stability of periodic waves of finite amplitude on the surface of a deep fluid, Journal of Applied Mechanics and Technical Physics 9 (1968).
- V. E. Zakharov, V. S. L'vov and G. Falkovich, Kolmogorov Spectra of Turbulence I: Wave Turbulence, Springer, 1992.
- S. Nazarenko, Wave Turbulence, Springer, 2011.
