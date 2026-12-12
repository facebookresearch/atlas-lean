# Bretherton–Garrett wave-action conservation theorem

For slowly modulated linear waves in a slowly varying, moving, conservative medium, wave energy is not conserved but wave action, the intrinsic energy density divided by the intrinsic frequency, is conserved and transported at the group velocity.

## Statement

Let a linear, non-dissipative wave system be governed by a Lagrangian density depending on position $\mathbf{x}\in\mathbb{R}^d$ and time $t$ only through slow variables $(\mathbf X,T)=(\delta\mathbf x,\delta t)$, $0<\delta\ll 1$, and let the medium move with a slowly varying mean velocity $\mathbf U(\mathbf X,T)$. Seek a modulated wavetrain with real phase $\theta$, local wavenumber $\mathbf k=\nabla_{\mathbf x}\theta$, absolute frequency $\omega=-\partial_t\theta$ and slowly varying amplitude. Assume a single smooth dispersion branch

$$
\omega=\Omega(\mathbf k,\mathbf X,T)=\mathbf k\cdot\mathbf U(\mathbf X,T)+\hat\omega(\mathbf k,\mathbf X,T),
$$

with intrinsic frequency $\hat\omega\neq 0$, and assume the rays are smooth with no caustics and no critical levels on the region considered. Let $\hat E$ be the phase-averaged wave energy density measured in the frame moving with $\mathbf U$, define the wave action density $\mathcal A=\hat E/\hat\omega$ and the group velocity $\mathbf c_g=\nabla_{\mathbf k}\Omega=\mathbf U+\nabla_{\mathbf k}\hat\omega$. Then, to leading order in $\delta$,

$$
\partial_t\mathbf k+\nabla\omega=0,\qquad \partial_t\mathcal A+\nabla\cdot(\mathbf c_g\mathcal A)=0,
$$

and along rays $d\mathbf x/dt=\mathbf c_g$ one has $d\mathbf k/dt=-\nabla_{\mathbf x}\Omega$ and $d\omega/dt=\partial_t\Omega$. Equivalently, $\mathcal A$ times the volume of an infinitesimal ray tube is constant along the rays; in a steady medium $\omega$ is constant along rays. Here $\mathcal A=\partial\overline{\mathcal L}/\partial\omega$, where $\overline{\mathcal L}$ is Whitham's phase-averaged Lagrangian, and the conservation law is the Euler–Lagrange equation of the averaged variational principle for $\theta$.

## Depends on

- [Dispersion relation from surface conditions](../dispersion-of-surface-gravity-waves/dispersion-from-surface-conditions.md)

## Proof depends on

None.

## Sources

- F. P. Bretherton and C. J. R. Garrett, Wavetrains in inhomogeneous moving media, Proceedings of the Royal Society of London A 302 (1968).
- G. B. Whitham, A general approach to linear and non-linear dispersive waves using a Lagrangian, Journal of Fluid Mechanics 22 (1965).
- G. B. Whitham, Linear and Nonlinear Waves, Wiley, 1974.
- O. Bühler, Waves and Mean Flows, Cambridge University Press, 2009.
