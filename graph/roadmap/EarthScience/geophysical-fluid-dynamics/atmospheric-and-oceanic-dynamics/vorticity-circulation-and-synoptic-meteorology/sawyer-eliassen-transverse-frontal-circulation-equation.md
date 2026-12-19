# Sawyer–Eliassen transverse frontal circulation equation

In a straight front forced by geostrophic confluence, the cross-front circulation $(u_a, w) = (-\partial_z\psi, \partial_x\psi)$ satisfies $N^2\psi_{xx} - 2S^2\psi_{xz} + F^2\psi_{zz} = 2Q_1$, elliptic exactly when $fq > 0$; with zero boundary streamfunction, positive definite coefficients and nonnegative nonzero forcing it is thermally direct.

Consider a Boussinesq fluid on an $f$-plane ($f \ne 0$) in a channel $\Omega = (-L, L)\times(0, H)$ of the cross-front plane $(x, z)$. The geostrophic flow is a prescribed confluent deformation plus an along-front jet, $u_g = -\alpha x$ and $v_g = \alpha y + v(x, z, t)$ with constant $\alpha$, whose own acceleration is balanced by a prescribed pressure field; the buoyancy is $b(x, z, t)$, and thermal wind balance $fv_z = b_x$ holds at all times. Under the geostrophic-momentum approximation the along-front momentum and buoyancy equations are

$$
v_t + (-\alpha x + u_a)v_x + wv_z + \alpha v + fu_a = 0, \qquad b_t + (-\alpha x + u_a)b_x + wb_z = 0,
$$

with $u_a = -\psi_z$ and $w = \psi_x$ (so $\partial_xu_a + \partial_zw = 0$). Write $N^2 = b_z$, $S^2 = b_x$, $F^2 = f(f + v_x)$ and $Q_1 = -(\partial_xu_g\,b_x + \partial_xv_g\,b_y) = \alpha b_x$. Then:

**Equation.** $\psi$ satisfies the Sawyer–Eliassen equation

$$
N^2\psi_{xx} - 2S^2\psi_{xz} + F^2\psi_{zz} = 2Q_1.
$$

**Ellipticity.** The equation is elliptic at a point if and only if $F^2N^2 - S^4 > 0$, and $F^2N^2 - S^4 = fq$ with potential vorticity $q = (f + v_x)b_z - v_zb_x$.

**Direct circulation.** Suppose the coefficients are continuous on the closure of $\Omega$ with $N^2 > 0$ and $fq > 0$ there, $\alpha > 0$, $b \in C^1$ with $b_x \ge 0$ and $b_x \not\equiv 0$, and $\psi \in C^2(\Omega)$, continuous on the closure, vanishes on $\partial\Omega$ ($w = 0$ at ground and lid, and no ageostrophic cross-front transport at $x = \pm L$; the geostrophic inflow $u_g = -\alpha x$ there is prescribed separately). Then $\psi < 0$ in $\Omega$ and $\iint_\Omega wb\,dx\,dz > 0$: the ageostrophic circulation transports buoyancy upward in the integrated, thermally direct sense.

## Depends on

- [Hoskins Q-vector form of the quasi-geostrophic omega equation](hoskins-q-vector-form-of-omega-equation.md)
- [Petterssen kinematic horizontal frontogenesis function](petterssen-kinematic-frontogenesis-function.md)
- [Thermal wind from hydrostatic and geostrophic balance](../../thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Proof depends on

- [Thermal wind from hydrostatic and geostrophic balance](../../thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Expansion

Take $f\partial_z$ of the momentum equation minus $\partial_x$ of the buoyancy equation; the time derivatives cancel because $fv_z - b_x \equiv 0$, the advective terms cancel for the same reason, and with $w_z = -\partial_xu_a$ what remains is $F^2\partial_zu_a - 2S^2\partial_xu_a - N^2w_x + 2\alpha b_x = 0$. For the last statement, the coefficient matrix is positive definite, so the strong maximum principle applied to $L\psi = 2\alpha b_x \ge 0$ gives $\psi < 0$; then $\iint wb = -\iint\psi b_x > 0$ by integration by parts.

## Sources

- J. S. Sawyer, The vertical circulation at meteorological fronts and its relation to frontogenesis, Proc. Roy. Soc. A 234 (1956), 346–362, [DOI:10.1098/rspa.1956.0039](https://doi.org/10.1098/rspa.1956.0039)
- A. Eliassen, On the vertical circulation in frontal zones, Geofys. Publ. 24 (1962), 147–160
