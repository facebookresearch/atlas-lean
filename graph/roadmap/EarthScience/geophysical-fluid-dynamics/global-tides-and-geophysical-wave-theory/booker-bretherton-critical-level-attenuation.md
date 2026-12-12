# Booker–Bretherton critical-level attenuation theorem

A steady internal gravity wave crossing a critical level of a stably stratified shear flow with critical Richardson number above one quarter has its momentum flux reduced by the factor $\exp(-2\pi\sqrt{\mathrm{Ri}_c-1/4})$.

## Statement

Consider an inviscid, non-diffusive Boussinesq fluid of reference density $\rho_0$ with horizontal mean flow $U(z)$ and squared buoyancy frequency $N^2(z)$, both real-analytic near a height $z_c$. For a linear disturbance $w=\operatorname{Re}\{\hat w(z)e^{ik(x-ct)}\}$ with $k>0$, the vertical-velocity amplitude satisfies the Taylor–Goldstein equation

$$
\hat w''+\left[\frac{N^2}{(U-c)^2}-\frac{U''}{U-c}-k^2\right]\hat w=0 .
$$

Let $c$ be real, let $U(z_c)=c$ with $U'(z_c)\neq 0$, and assume

$$
\mathrm{Ri}_c=\frac{N^2(z_c)}{U'(z_c)^2}>\frac14,\qquad \mu=\sqrt{\mathrm{Ri}_c-\tfrac14}.
$$

The phase-averaged vertical flux of horizontal momentum is $\tau(z)=-\frac{\rho_0}{2k}\operatorname{Im}\left(\overline{\hat w}\,\hat w'\right)$.

(i) Eliassen–Palm: on every interval where $U\neq c$, $\tau$ is constant.

(ii) Near $z_c$ the Frobenius exponents are $\tfrac12\pm i\mu$. Define the solution across $z_c$ as the limit of solutions with phase speed $c+i\delta$, $\delta\to 0^+$ (the causal choice), which continues $(z-z_c)^{1/2\pm i\mu}$ through the half plane not containing the displaced critical point. If, in a neighbourhood of $z_c$, $\hat w$ is the single Frobenius branch whose energy flux $\rho_0(c-U)\tau$ points away from the side of incidence on both sides of $z_c$ (a wave incident from one side with no wave incident from the other), then

$$
|\tau|_{\text{transmitted}}=e^{-2\pi\mu}\,|\tau|_{\text{incident}},
$$

and the wave amplitude is reduced by $e^{-\pi\mu}$. The deficit of momentum flux is deposited into the mean flow at the critical level; for $\mathrm{Ri}_c\gg 1/4$ the wave is almost completely absorbed.

## Depends on

- [Brunt–Väisälä frequency of a stratified ocean](../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-sq-sign-ocean.md)

## Proof depends on

None.

## Sources

- J. R. Booker and F. P. Bretherton, The critical layer for internal gravity waves in a shear flow, Journal of Fluid Mechanics 27 (1967).
- A. Eliassen and E. Palm, On the transfer of energy in stationary mountain waves, Geofysiske Publikasjoner 22 (1961).
- J. W. Miles, On the stability of heterogeneous shear flows, Journal of Fluid Mechanics 10 (1961).
