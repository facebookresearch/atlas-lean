# Boussinesq nondimensionalization and the Rayleigh number

Diffusive scaling turns the Boussinesq convection equations at a point into their nondimensional form with coefficients $1/\mathrm{Pr}$ and $\mathrm{Ra}$, and back.

Let $H, \kappa, \nu, \rho_0, \Delta T > 0$ and $g, \alpha, T_0 \in \mathbb{R}$, and let $u = (u_1, u_2, u_3)$, $p$ and $\theta$ be real functions of $z = (z_0, z_1, z_2, z_3) \in \mathbb{R}^4$, where $z_0$ is time and $z_3$ points upwards. A partial derivative $\partial_i$ is the derivative in the coordinate $z_i$ alone, taken to be $0$ where it does not exist; $\nabla^2 = \partial_1^2 + \partial_2^2 + \partial_3^2$ and $D_U f = \partial_0 f + \sum_{k=1}^{3} U_k\,\partial_k f$. For a point $z$ let $\tilde{z} = (\kappa z_0 / H^2, z_1 / H, z_2 / H, z_3 / H)$, and let $U_j(z) = (\kappa / H)\,u_j(\tilde{z})$, $P(z) = (\rho_0 \kappa \nu / H^2)\,p(\tilde{z})$ and $T(z) = T_0 + \Delta T\,\theta(\tilde{z})$. Then

$$\sum_{j=1}^{3} \partial_j U_j = 0, \qquad D_U U_j = -\frac{1}{\rho_0}\,\partial_j P + \nu\,\nabla^2 U_j + g\alpha\,(T - T_0)\,\delta_{j3} \ (j = 1, 2, 3), \qquad D_U T = \kappa\,\nabla^2 T$$

hold at $z$ if and only if

$$\sum_{j=1}^{3} \partial_j u_j = 0, \qquad \frac{1}{\mathrm{Pr}}\,D_u u_j = -\partial_j p + \nabla^2 u_j + \mathrm{Ra}\,\theta\,\delta_{j3} \ (j = 1, 2, 3), \qquad D_u \theta = \nabla^2 \theta$$

hold at $\tilde{z}$, where $\mathrm{Pr} = \nu / \kappa$ and $\mathrm{Ra} = g \alpha \Delta T H^3 / (\nu \kappa)$.

## Sources

- D. Slinn, *Hydrodynamic Stability*, Lecture 11, University of Florida, <https://faculty.eng.ufl.edu/donald-slinn/wp-content/uploads/sites/326/2020/11/Stability-lecture-11.pdf>, p. 2: the length, time and velocity scales and the Prandtl and Rayleigh numbers (the lecture writes $\mathrm{Ra}$ with $\beta h^4$ where this page has $\Delta T H^3$). The pressure and temperature scales and the equivalence are derived here.
