# Barotropic Rossby wave group velocity and stationary wavenumber

For barotropic Rossby waves in a uniform zonal flow $U$ on a beta-plane, $\omega = Uk - \beta k/(k^2 + l^2)$; differentiating gives zonal group velocity $U + \beta(k^2 - l^2)/(k^2 + l^2)^2$, and stationary waves ($\omega = 0$, $k \ne 0$) exist only for $U > 0$, with total wavenumber $\sqrt{\beta/U}$ and energy moving downstream.

Let $\beta > 0$ and $U \in \mathbb{R}$, and consider plane-wave solutions $\psi = \mathrm{Re}[\hat\psi e^{i(kx + ly - \omega t)}]$ of the linearized barotropic vorticity equation $(\partial_t + U\partial_x)\nabla^2\psi + \beta\partial_x\psi = 0$ with real $(k, l) \ne (0, 0)$ and $K^2 = k^2 + l^2$. Then $\omega = Uk - \beta k/K^2$ and the group velocity $\mathbf{c}_g = (\partial\omega/\partial k, \partial\omega/\partial l)$ is

$$
c_{gx} = U + \frac{\beta(k^2 - l^2)}{K^4}, \qquad c_{gy} = \frac{2\beta kl}{K^4}.
$$

**Direction relative to the flow.** Energy moves eastward relative to the flow ($c_{gx} > U$) if and only if $\lvert k\rvert > \lvert l\rvert$, and westward if and only if $\lvert k\rvert < \lvert l\rvert$. For $k \ne 0$ the zonal phase speed $\omega/k = U - \beta/K^2$ is always westward relative to the flow.

**Stationary waves.** A wave with $k \ne 0$ is stationary ($\omega = 0$) if and only if $U = \beta/K^2$, so $U > 0$ is necessary and the total wavenumber is

$$
K_s = \sqrt{\frac{\beta}{U}}.
$$

**Downstream energy.** For a stationary wave, $c_{gx} = 2Uk^2/K_s^2 > 0$ and $c_{gy} = 2Ukl/K_s^2$: energy propagates downstream from its source.

The stationary wavelength measured along the total wavevector is $2\pi/K_s$; for example, $U = 15\ \mathrm{m\,s^{-1}}$ at $45^\circ$ latitude ($\beta \approx 1.62\times10^{-11}\ \mathrm{m^{-1}\,s^{-1}}$) gives $2\pi/K_s \approx 6000\ \mathrm{km}$.

## Depends on

- [Zonal phase speed of a Rossby wave](../../rossby-waves/rossby-phase-speed.md)
- [Beta-plane approximation and Coriolis parameter linearization](../rotating-equations-and-balanced-winds/beta-plane-approximation-and-coriolis-parameter-linearization.md)

## Proof depends on

- [Zonal phase speed of a Rossby wave](../../rossby-waves/rossby-phase-speed.md)

## Sources

- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Sections 6.4 and 6.6, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 5.7, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
