# Eddington luminosity

In a radiative layer of a star in hydrostatic equilibrium, gas pressure decreases outward exactly when the local luminosity is below $4\pi cGm/\kappa$. At that luminosity the radiation force balances gravity; above it the radiation force exceeds gravity.

Let a spherical star satisfy hydrostatic equilibrium $dP/dr = -Gm\rho/r^2$ with total pressure $P = P_{\mathrm{gas}} + P_{\mathrm{rad}}$, $P_{\mathrm{rad}} = aT^4/3$. At a radius $r > 0$ with $\rho(r) > 0$ and $m(r) > 0$, let energy be carried by radiative diffusion with Rosseland mean opacity $\kappa(r) > 0$, so that

$$
\frac{dP_{\mathrm{rad}}}{dr} = -\frac{\kappa\rho\,l}{4\pi c\,r^2},
$$

where $l(r)$ is the luminosity through the sphere of radius $r$ and $c$ the speed of light.

**Theorem.** At such a radius,

$$
\frac{dP_{\mathrm{gas}}}{dr} < 0 \quad\Longleftrightarrow\quad l(r) < l_{\mathrm{Edd}}(r) := \frac{4\pi cGm(r)}{\kappa(r)}.
$$

Hence if the gas pressure decreases outward throughout a radiative region, the luminosity is below the local Eddington value there. Under the stated diffusion model the gas-pressure gradient vanishes at equality and is positive only for $l>l_{\mathrm{Edd}}$. For electron-scattering opacity $\kappa = 0.2(1 + X)\ \mathrm{cm^2\,g^{-1}}$ with hydrogen mass fraction $X = 0.7$, the surface value is about $3.8 \times 10^4\,(M/M_\odot)\,L_\odot$.

## Depends on

None.

## Proof depends on

None.

## Expansion

$dP_{\mathrm{gas}}/dr = dP/dr - dP_{\mathrm{rad}}/dr = -\frac{\rho}{r^2}\big(Gm - \frac{\kappa l}{4\pi c}\big)$, which is negative exactly when $\kappa l < 4\pi cGm$, since $\rho/r^2 > 0$. The radiative-flux form of $dP_{\mathrm{rad}}/dr$ is the diffusion approximation, which the source derives from $dT/dr$ in radiative equilibrium.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 5–6](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter5-6.pdf), Section 5.4, Eqs. (5.36)–(5.38).
- MIT OpenCourseWare, 8.284 *Modern Astrophysics*, Spring 2006, [readings by session](https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/), sessions 13–14 (radiative transport, opacities).
