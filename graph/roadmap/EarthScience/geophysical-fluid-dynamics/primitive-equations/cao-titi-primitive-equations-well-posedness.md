# Cao–Titi global well-posedness of the 3D viscous primitive equations

Cao and Titi (2007) state that the three-dimensional viscous hydrostatic primitive equations of large-scale ocean and atmosphere dynamics admit a unique global-in-time strong solution for arbitrarily large initial data in $H^1$ that satisfy the lateral no-flow condition and the barotropic incompressibility constraint.

Let $M \subset \mathbb{R}^2$ be a smooth bounded horizontal domain, $h > 0$, and $\Omega = M \times (-h, 0)$ with upper lid $\Gamma_u = M \times \{0\}$, bottom $\Gamma_b = M \times \{-h\}$, and lateral wall $\Gamma_l = \partial M \times (-h, 0)$. Consider the three-dimensional viscous primitive equations for the horizontal velocity $\mathbf{v} = (v_1, v_2)$, vertical velocity $w$, pressure $p$, and temperature $T$, with positive viscosities and diffusivities $\nu_h, \nu_z, \kappa_h, \kappa_z > 0$, Coriolis parameter $f = f_0 + \beta y$, and heat source $Q \in H^1(\Omega)$:

$$
\begin{aligned}
\partial_t \mathbf{v} + (\mathbf{v} \cdot \nabla_h)\mathbf{v} + w\,\partial_z \mathbf{v} + \nabla_h p + f\mathbf{v}^\perp &= \nu_h \Delta_h \mathbf{v} + \nu_z \partial_{zz}\mathbf{v}, \\
\partial_z p + T &= 0, \\
\partial_t T + (\mathbf{v} \cdot \nabla_h)T + w\,\partial_z T &= \kappa_h \Delta_h T + \kappa_z \partial_{zz} T + Q, \\
\nabla_h \cdot \mathbf{v} + \partial_z w &= 0,
\end{aligned}
$$

subject to $\partial_z \mathbf{v} = \mathbf{0}$, $w = 0$ and $\partial_z T + \alpha T = 0$ (with $\alpha > 0$) on $\Gamma_u$; $\partial_z \mathbf{v} = \mathbf{0}$, $w = 0$ and $\partial_z T = 0$ on $\Gamma_b$; and $\mathbf{v} \cdot \mathbf{n} = 0$, $\partial_n \mathbf{v} \times \mathbf{n} = \mathbf{0}$ and $\partial_n T = 0$ on $\Gamma_l$.

Cao and Titi (2007, Theorem 1, pp. 249–266) state that for every initial datum $(\mathbf{v}_0, T_0) \in H^1(\Omega)$ satisfying $\mathbf{v}_0 \cdot \mathbf{n} = 0$ on $\Gamma_l$ (in the sense of traces, at every depth and not only for the vertical mean) and the barotropic incompressibility constraint $\nabla_h \cdot \int_{-h}^0 \mathbf{v}_0\,dz = 0$ in $M$, and every $t_f > 0$, there is a strong solution $(\mathbf{v}, T)$ on $[0, t_f]$ with

$$
(\mathbf{v}, T) \in C([0, t_f]; H^1(\Omega)) \cap L^2(0, t_f; H^2(\Omega)), \qquad (\partial_t \mathbf{v}, \partial_t T) \in L^2(0, t_f; L^2(\Omega)),
$$

that this strong solution is unique, and that it depends continuously on the initial datum: if initial data converge to $(\mathbf{v}_0, T_0)$ in $H^1(\Omega)$, the corresponding strong solutions converge to $(\mathbf{v}, T)$ in $L^2(\Omega)$, uniformly in $t \in [0, t_f]$.

## Expansion

Decomposition into proof-ready sub-goals, following the outline that Cao and Titi (2007, Sections 2–4) give:

1. Barotropic–baroclinic decomposition $\mathbf{v} = \bar{\mathbf{v}} + \tilde{\mathbf{v}}$ with $\bar{\mathbf{v}} = h^{-1}\int_{-h}^0 \mathbf{v}\,dz$ and the two-dimensional barotropic vorticity/pressure formulation.
2. Local-in-time existence and uniqueness of strong $H^1$ solutions via Galerkin approximation and Lions–Temam–Wang weak solutions.
3. Global $L^2$ energy and $L^6$ a priori estimate for the baroclinic component $\tilde{\mathbf{v}}$, breaking the three-dimensional Navier–Stokes supercriticality by exploiting the $z$-independence of the surface pressure.
4. Global $L^2$ bounds on $\partial_z \mathbf{v}$ and $\nabla_h \bar{\mathbf{v}}$, followed by closing the full $H^1$ norm and proving uniqueness and continuous dependence.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Cao and E. S. Titi, *Global well-posedness of the three-dimensional viscous primitive equations of large scale ocean and atmosphere dynamics*, Ann. of Math. 166(1) (2007), 245–267, [DOI:10.4007/annals.2007.166.245](https://doi.org/10.4007/annals.2007.166.245), Theorem 1, pp. 249–266 (not read; unverified).
- J.-L. Lions, R. Temam, and S. Wang, *New formulations of the primitive equations of atmosphere and applications*, Nonlinearity 5(2) (1992), 237–288, [DOI:10.1088/0951-7715/5/2/001](https://doi.org/10.1088/0951-7715/5/2/001), Sections 2–3 (not read; unverified).
- I. Kukavica and M. Ziane, *On the regularity of the primitive equations of the ocean*, Nonlinearity 20(12) (2007), 2739–2753, [DOI:10.1088/0951-7715/20/12/001](https://doi.org/10.1088/0951-7715/20/12/001), Theorem 1.1 (not read; unverified).
