# Coastal Ekman upwelling transport and baroclinic deformation scale

For an equatorward alongshore wind at an eastern ocean boundary, a reduced-gravity layer has an exact balanced response in which the offshore Ekman transport $\tau^y/(\rho_0f)$ is fed by upwelling in a coastal band of e-folding width $L_R = \sqrt{g'H}/f$, whose total upward flux per unit coastline equals the magnitude of that offshore transport.

Let $f > 0$ be constant (Northern Hemisphere), let the coast be $x = 0$ with ocean in $x < 0$ and $y$ alongshore northward, and let a uniform equatorward wind stress $\tau^y < 0$ act for $t \ge 0$, with nothing depending on $y$. Model the upper ocean as a linear reduced-gravity layer of rest thickness $H > 0$, reduced gravity $g' > 0$ and reference density $\rho_0 > 0$ over a motionless deep layer, with the stress acting as a body force on the layer and layer thickness $H + \eta$:

$$
u_t - fv = -g'\eta_x, \qquad v_t + fu = \frac{\tau^y}{\rho_0H}, \qquad \eta_t + Hu_x = 0, \qquad u(0, t) = 0,
$$

with bounded fields as $x \to -\infty$. Set $L_R = \sqrt{g'H}/f$ and $A = \tau^y/(\rho_0fH)$. Then the **balanced response**

$$
u = A\left(1 - e^{x/L_R}\right), \qquad v = fA\,t\,e^{x/L_R}, \qquad \eta = \frac{HA}{L_R}\,t\,e^{x/L_R},
$$

with initial data $u(x, 0) = A(1 - e^{x/L_R})$ and $v = \eta = 0$, is an exact solution, and for it:

**Offshore transport.** The layer transport $Hu$ tends to the Ekman transport $M_x = \tau^y/(\rho_0f) < 0$ (offshore) far from the coast and vanishes at the coast.

**Upwelling band.** The interface rises at the rate $w_i = -\eta_t = -(HA/L_R)e^{x/L_R} > 0$, and $\int_{-\infty}^0 w_i\,dx = \lvert M_x\rvert$ at every $t \ge 0$, of which the fraction $1 - e^{-1} \approx 0.63$ occurs within $L_R$ of the coast.

**Coastal jet.** The equatorward jet $v$ and the interface displacement grow linearly in time; the linear model ceases to apply once $\lvert\eta\rvert$ becomes comparable with $H$.

**Start from rest.** The exponential band describes only the balanced response above. The solution starting from rest equals the balanced response plus the free solution of the unforced equations with initial data $u = -A(1 - e^{x/L_R})$, $v = \eta = 0$. Far offshore it is the uniform inertial solution $u = A(1 - \cos ft)$, $v = A\sin ft$, and continuity gives the spatially integrated upwelling

$$
\int_{-\infty}^0 w_i\,dx = H\left[u(0, t) - u(-\infty, t)\right] = -HA\,(1 - \cos ft),
$$

which vanishes at $t = 0$ and whose average over any integer number of inertial periods $2\pi/f$ equals $-HA = \lvert M_x\rvert$. The local upwelling profile of the response from rest is not the exponential band, and this page makes no claim about its time average.

## Depends on

- [Vertically integrated Ekman transport](../../ekman-transport-and-ekman-pumping/ekman-transport.md)
- [External and internal Rossby radii of deformation](../rotating-equations-and-balanced-winds/rossby-radius-of-deformation-barotropic-and-baroclinic.md)

## Proof depends on

- [Vertically integrated Ekman transport](../../ekman-transport-and-ekman-pumping/ekman-transport.md)

## Expansion

Substituting $u = A(1 - e^{x/L})$, $v = Cte^{x/L}$, $\eta = Bte^{x/L}$ gives $fA = \tau^y/(\rho_0H)$ from the $v$ equation, $B = HA/L$ from continuity, $C = fA$, and $f^2A = g'HA/L^2$ from the $u$ equation, so $L = \sqrt{g'H}/f$. The integral equals $H[u(0) - u(-\infty)]$ by continuity, and $-HA = \lvert M_x\rvert$. The decomposition from rest follows from linearity. Far offshore, beyond the reach of gravity waves from the coast, $\eta_x = 0$, so $u_t - fv = 0$ and $v_t + fu = fA$ with zero initial data, giving the inertial solution; the integrated identity uses only continuity and $u(0, t) = 0$.

## Sources

- A. E. Gill, Atmosphere–Ocean Dynamics, Academic Press (1982), Section 10.11, [DOI:10.1016/S0074-6142(08)60035-2](https://doi.org/10.1016/S0074-6142(08)60035-2)
- B. Cushman-Roisin and J.-M. Beckers, Introduction to Geophysical Fluid Dynamics, 2nd ed., Academic Press (2011), Chapter 15, section “The Upwelling Process”, [DOI:10.1016/B978-0-12-088759-0.00015-8](https://doi.org/10.1016/B978-0-12-088759-0.00015-8)
