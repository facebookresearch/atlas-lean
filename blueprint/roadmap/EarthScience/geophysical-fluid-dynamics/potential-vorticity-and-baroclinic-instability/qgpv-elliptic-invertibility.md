# Elliptic invertibility of three-dimensional quasi-geostrophic potential vorticity

In a stratified quasi-geostrophic channel with $\psi = 0$ on both lateral walls, the interior potential vorticity anomaly together with top and bottom boundary buoyancy uniquely determines the geostrophic streamfunction, velocity, and buoyancy fields.

Let $L_x, L_y, H > 0$, $f_0 \in \mathbb{R} \setminus \{0\}$, and let $N \in C^1([0, H])$ satisfy $0 < N_{\min} \le N(z) \le N_{\max}$ on $[0, H]$. Let $\Omega = \mathbb{T}_{L_x} \times (0, L_y) \times (0, H)$ be a zonally $L_x$-periodic channel with lateral walls at $y \in \{0, L_y\}$ and flat horizontal boundaries at $z \in \{0, H\}$. Consider the mixed elliptic boundary-value problem for the [QGPV](quasi-geostrophic-potential-vorticity-equation.md) anomaly $q' = q - \beta y \in L^2(\Omega)$ and boundary buoyancy data $b_0, b_H \in L^2(\mathbb{T}_{L_x} \times (0, L_y))$:

$$
\nabla_h^2 \psi + \frac{\partial}{\partial z}\!\left(\frac{f_0^2}{N(z)^2}\frac{\partial\psi}{\partial z}\right) = q' \quad \text{in } \Omega,
$$

with Dirichlet wall condition $\psi = 0$ on $y \in \{0, L_y\}$ and Neumann boundary buoyancy conditions $\partial_z \psi = b_0/f_0$ on $z = 0$, $\partial_z \psi = b_H/f_0$ on $z = H$.

Then the associated symmetric bilinear form on $V = \{\psi \in H^1(\Omega) : \psi|_{y=0} = \psi|_{y=L_y} = 0\}$,

$$
a(\psi, \phi) = \int_\Omega \left(\nabla_h \psi \cdot \nabla_h \phi + \frac{f_0^2}{N(z)^2}\frac{\partial\psi}{\partial z}\frac{\partial\phi}{\partial z}\right) dV,
$$

is continuous and strictly coercive on $V$ (by the Poincare inequality in $y$), so for every $(q', b_0, b_H)$ there exists a unique weak solution $\psi \in V$ satisfying the elliptic QGPV inversion problem. In particular, any two $C^2(\overline{\Omega})$ streamfunctions sharing the same $(q', b_0, b_H)$ and zero wall values are identical.

## Depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](quasi-geostrophic-potential-vorticity-equation.md)

## Proof depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](quasi-geostrophic-potential-vorticity-equation.md)

## Sources

- B. J. Hoskins, M. E. McIntyre, and A. W. Robertson, *On the use and significance of isentropic potential vorticity maps*, Q. J. R. Meteorol. Soc. 111(470) (1985), 877–946, Section 5, [DOI:10.1002/qj.49711147002](https://doi.org/10.1002/qj.49711147002).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 5.4, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
