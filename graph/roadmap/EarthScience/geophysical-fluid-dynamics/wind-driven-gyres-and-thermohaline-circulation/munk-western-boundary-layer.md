# Munk western boundary layer and recirculation overshoot

Replacing bottom drag with lateral eddy viscosity $A_H > 0$ in the barotropic gyre equation yields a western boundary layer of width $\delta_M = (A_H/\beta)^{1/3}$ whose no-slip solution decays eastward as a damped oscillation with an exact $1 + e^{-\pi/\sqrt{3}}$ transport overshoot.

Let $L_x, L_y, \rho_0, \beta, A_H > 0$, define the **Munk boundary-layer width** $\delta_M = (A_H/\beta)^{1/3} > 0$, and consider the biharmonic wind-driven gyre equation on $[0, L_x] \times [0, L_y]$,

$$
\beta\,\frac{\partial\psi}{\partial x} - A_H\,\nabla^4 \psi = \frac{1}{\rho_0}\left(\frac{\partial\tau^y}{\partial x} - \frac{\partial\tau^x}{\partial y}\right),
$$

with no-slip impermeable boundary conditions $\psi = \partial_x \psi = 0$ at $x = 0, L_x$ and impermeable free-slip ($\psi = \nabla^2\psi = 0$) or no-slip ($\psi = \partial_y\psi = 0$) conditions at $y = 0, L_y$ (assuming wind-stress curl vanishes at $y = 0, L_y$). In the boundary-layer limit $\delta_M \ll L_x, L_y$, the leading-order homogeneous zonal boundary-layer equation is

$$
\frac{\partial\psi_{\mathrm{BL}}}{\partial x} - \delta_M^3\,\frac{\partial^4\psi_{\mathrm{BL}}}{\partial x^4} = 0,
$$

whose nonzero characteristic roots satisfy $\lambda^3 = \delta_M^{-3}$:

$$
\lambda_1 = \frac{1}{\delta_M} > 0, \qquad \lambda_{2,3} = \frac{-1 \pm i\sqrt{3}}{2\delta_M}.
$$

**Asymmetric boundary selection.** At the eastern wall $x = L_x$, only one root ($\lambda_1$) decays inward, which cannot close an $O(1)$ boundary jump from a nonzero [Sverdrup interior](../sverdrup-balance/sverdrup-transport.md) $\psi_I(x, y)$ (forcing $\psi_I(L_x, y) = O(\delta_M)$ to leading order); at the western wall $x = 0$, two roots ($\lambda_2, \lambda_3$) decay eastward, uniquely closing an $O(1)$ jump with both no-slip conditions $\psi = \partial_x \psi = 0$.

**Munk boundary-layer profile and overshoot.** Matching to $\psi_I(0, y)$ yields the leading-order western boundary-layer streamfunction ($X = x/\delta_M \ge 0$):

$$
\psi(x, y) = \psi_I(0, y)\left[1 - e^{-X/2}\!\left(\cos\frac{\sqrt{3}\,X}{2} + \frac{1}{\sqrt{3}}\sin\frac{\sqrt{3}\,X}{2}\right)\right].
$$

Its normalized $X$-derivative is

$$
\frac{\partial\psi}{\partial X} = \psi_I(0, y)\,\frac{2}{\sqrt{3}}\,e^{-X/2}\sin\!\left(\frac{\sqrt{3}\,X}{2}\right),
$$

which vanishes first at $X_* = 2\pi/\sqrt{3}$, where $\psi/\psi_I(0, y)$ attains its global maximum

$$
1 + \exp\!\left(-\frac{\pi}{\sqrt{3}}\right) \approx 1.1630,
$$

predicting a $16.3\%$ counter-current recirculation overshoot seaward of the western boundary jet, absent from [Stommel's monotonic boundary layer](stommel-westward-intensification.md).

## Depends on

- [Stommel barotropic wind-driven gyre equation](stommel-gyre-vorticity-model.md)
- [Stommel's theorem on westward intensification of wind-driven gyres](stommel-westward-intensification.md)
- [Sverdrup balance gives the meridional transport](../sverdrup-balance/sverdrup-transport.md)

## Proof depends on

- [Stommel barotropic wind-driven gyre equation](stommel-gyre-vorticity-model.md)
- [Sverdrup balance gives the meridional transport](../sverdrup-balance/sverdrup-transport.md)

## Sources

- W. H. Munk, *On the wind-driven ocean circulation*, J. Meteorol. 7(2) (1950), 80–93, [DOI:10.1175/1520-0469(1950)007<0080:OTWDOC>2.0.CO;2](https://doi.org/10.1175/1520-0469(1950)007<0080:OTWDOC>2.0.CO;2).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 19.2, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 5.4, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
