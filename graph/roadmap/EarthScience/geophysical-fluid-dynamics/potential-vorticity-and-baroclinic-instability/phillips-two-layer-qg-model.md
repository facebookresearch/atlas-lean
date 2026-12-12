# Phillips two-layer quasi-geostrophic model

The Phillips two-layer quasi-geostrophic model is the minimal vertical discretization of stratified rotating $\beta$-plane dynamics, coupling two immiscible constant-density fluid layers through vortex stretching at their shared interface.

Let $f_0 \in \mathbb{R} \setminus \{0\}$, $\beta \in \mathbb{R}$, reduced gravity $g' = g(\rho_2 - \rho_1)/\rho_0 > 0$, and undisturbed layer depths $H_1, H_2 > 0$. Define the inverse squared layer deformation parameters $F_j = f_0^2 / (g' H_j) > 0$ for $j \in \{1, 2\}$ (for equal depths $H_1 = H_2 = H$, $F_1 = F_2 = F = f_0^2/(g' H) = 1/(2 L_d^2)$, where $L_d = \sqrt{g' H/2}/|f_0|$ is the internal deformation radius).

For geostrophic streamfunctions $\psi_1(x, y, t)$ (upper layer) and $\psi_2(x, y, t)$ (lower layer) of class $C^3$, the **layer potential vorticities** are

$$
q_1 = \nabla_h^2 \psi_1 + F_1(\psi_2 - \psi_1) + \beta y, \qquad q_2 = \nabla_h^2 \psi_2 + F_2(\psi_1 - \psi_2) + \beta y,
$$

and the inviscid **Phillips two-layer quasi-geostrophic equations** are the coupled material-conservation laws

$$
\frac{\partial q_1}{\partial t} + J(\psi_1, q_1) = 0, \qquad \frac{\partial q_2}{\partial t} + J(\psi_2, q_2) = 0,
$$

discretizing the [continuous 3D QGPV equation](quasi-geostrophic-potential-vorticity-equation.md) with the horizontal [Jacobian](../quasigeostrophic-energy-and-enstrophy/jacobian-antisymm-self.md).

## Depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](quasi-geostrophic-potential-vorticity-equation.md)
- [The Jacobian is antisymmetric and vanishes on the diagonal](../quasigeostrophic-energy-and-enstrophy/jacobian-antisymm-self.md)

## Proof depends on

None.

## Sources

- N. A. Phillips, *Energy transformations and meridional circulations associated with simple baroclinic waves in a two-level, quasi-geostrophic model*, Tellus 6(3) (1954), 273–286, [DOI:10.3402/tellusa.v6i3.8734](https://doi.org/10.3402/tellusa.v6i3.8734).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 6.16, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 5.3, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
