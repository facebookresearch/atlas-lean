# Homogeneous data reproduce the ODE dynamics

This page concerns the spatially explicit version of an allelopathic phytoplankton competition model with a fear effect, in which both species diffuse in a bounded habitat with no flux across its boundary. It asks how solutions that start from spatially constant densities relate to the non-spatial model.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive, the ODE system is

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $b$ is the ratio of the intrinsic growth rate of $x$ to that of $y$, $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. In the diffusive version the densities $x(s,t)$, $y(s,t)$ depend on a point $s$ of a bounded domain $\Omega$ and satisfy

$$\partial_t x = d_1 \Delta x + bx(1 - x - cy), \qquad \partial_t y = d_2 \Delta y + y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

with diffusion coefficients $d_1, d_2 > 0$, $\Delta$ the Laplacian in $s$, and Neumann conditions $\partial_\nu x = \partial_\nu y = 0$ on $\partial\Omega$, $\nu$ the outward normal. Initial data are spatially homogeneous when $x(\cdot,0) \equiv x_0$ and $y(\cdot,0) \equiv y_0$ are positive constants; such data reproduce the ODE dynamics when the solution stays constant in space and equals, at each time, the solution of the ODE system started from $(x_0, y_0)$.

**Theorem.** For the diffusive version on a bounded domain with Neumann conditions, spatially homogeneous data reproduce the ODE dynamics.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: Theorem km1 (Section 8).
