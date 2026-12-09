# Stommel's theorem on westward intensification of wind-driven gyres

For a rectangular $\beta$-plane ocean driven by sinusoidal zonal wind stress with $\beta > 0$ and small bottom drag $\delta_S = r/\beta \ll L_x$, the exact solution of Stommel's gyre equation concentrates the return flow into a boundary layer of width $\delta_S = r/\beta$ exclusively along the western boundary.

Let $L_x, L_y, \rho_0, \beta, r, \tau_0 > 0$, set the Stommel boundary-layer width $\delta_S = r/\beta > 0$, and prescribe the zonal wind stress $\tau^x(y) = -\tau_0 \cos(\pi y / L_y)$, $\tau^y \equiv 0$ in the [Stommel gyre vorticity model](stommel-gyre-vorticity-model.md), so the wind-stress curl is

$$
(\nabla \times \boldsymbol{\tau})_z = -\frac{\pi\tau_0}{L_y}\sin\!\left(\frac{\pi y}{L_y}\right).
$$

Let $m = \pi/L_y$, $\gamma = \tau_0 m / (\rho_0 r) > 0$, and let $A > 0 > B$ be the two real roots of $r\lambda^2 + \beta\lambda - r m^2 = 0$:

$$
A = -\frac{1}{2\delta_S} + \sqrt{\frac{1}{4\delta_S^2} + m^2} > 0, \qquad B = -\frac{1}{2\delta_S} - \sqrt{\frac{1}{4\delta_S^2} + m^2} < 0.
$$

**Exact closed-basin solution.** The unique solution on $[0, L_x] \times [0, L_y]$ vanishing on all four walls is

$$
\psi(x, y) = \frac{\gamma}{m^2}\sin\!\left(\frac{\pi y}{L_y}\right)\bigl(1 - p\,e^{Ax} - q\,e^{Bx}\bigr), \qquad p = \frac{1 - e^{B L_x}}{e^{A L_x} - e^{B L_x}}, \quad q = 1 - p.
$$

**Small-friction westward intensification.** In the small-friction limit $\epsilon = \delta_S / L_x \to 0^+$ with $L_y / L_x = O(1)$, the roots satisfy $A = O(\delta_S / L_y^2)$ and $B = -1/\delta_S + O(\delta_S / L_y^2)$, giving the uniformly valid matched asymptotic form

$$
\psi(x, y) \sim \frac{\pi\tau_0}{\rho_0 \beta L_y}\sin\!\left(\frac{\pi y}{L_y}\right)\left(L_x - x - L_x\,e^{-x/\delta_S}\right).
$$

Because $\beta > 0$, the rapidly decaying exponential $e^{-x/\delta_S}$ can match the eastern-wall-anchored [Sverdrup interior](../sverdrup-balance/sverdrup-transport.md) only at the western wall $x = 0$, producing an intensified western boundary current of width $\delta_S = r/\beta$ and peak meridional speed $O(L_x/\delta_S)$ larger than the interior flow.

## Depends on

- [Stommel barotropic wind-driven gyre equation](stommel-gyre-vorticity-model.md)
- [Sverdrup balance gives the meridional transport](../sverdrup-balance/sverdrup-transport.md)

## Proof depends on

- [Stommel barotropic wind-driven gyre equation](stommel-gyre-vorticity-model.md)
- [Sverdrup balance gives the meridional transport](../sverdrup-balance/sverdrup-transport.md)

## Sources

- H. Stommel, *The westward intensification of wind-driven ocean currents*, Trans. AGU 29(2) (1948), 202–206, [DOI:10.1029/TR029i002p00202](https://doi.org/10.1029/TR029i002p00202).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 19.1, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 5.5, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
