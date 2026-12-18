# Rhines–Young potential vorticity homogenization theorem

Rhines and Young (1982) state that in a steady, weakly forced, weakly diffusive geostrophic flow, potential vorticity becomes spatially uniform throughout any region of closed streamlines that is insulated from direct external forcing.

Let $D \subset \mathbb{R}^2$ be a simply connected domain bounded by a closed streamline $\Gamma = \partial D$ of a steady horizontal velocity field $\mathbf{u} = (-\partial_y\psi, \partial_x\psi) \in C^2(\overline{D})$ with $\psi$ constant on $\Gamma$ and $\nabla\psi \neq \mathbf{0}$ on a dense open subset of $D$. Suppose the potential vorticity $q \in C^2(\overline{D})$ satisfies the steady advection–diffusion equation

$$
J(\psi, q) = \kappa\,\nabla \cdot (K\,\nabla q) \quad \text{in } D,
$$

with a strictly positive diffusivity tensor $K \in C^1(\overline{D})$ ($K \ge k_0 I$, $k_0 > 0$) and small parameter $\kappa > 0$. Rhines and Young (1982, Section 2, eqs. (2.1)–(2.7), pp. 349–353), Batchelor (1956, Section 2, pp. 179–182), Pedlosky (1996, Section 3.6) and Vallis (2017, Section 20.5) state that:

1. in the limit $\kappa \to 0$ (assuming $q = q_0 + \kappa q_1 + O(\kappa^2)$ with $q_0, q_1 \in C^2(\overline{D})$), leading order gives $J(\psi, q_0) = 0$, so $q_0$ is constant on each regular closed streamline $C_\psi$ inside $D$, that is, on each closed curve on which $\psi$ is constant and $\nabla\psi \neq \mathbf{0}$. Near such a curve $q_0 = Q(\psi)$, where the function $Q$ may differ from one family of streamlines to another. With the unit normal $\mathbf{n} = \nabla\psi/|\nabla\psi|$ the first-order solvability condition on $C_\psi$ is

    $$
    0 = \oint_{C_\psi} (K\,\nabla q_0) \cdot \mathbf{n}\,ds = Q'(\psi)\oint_{C_\psi} (K\,\nabla\psi) \cdot \frac{\nabla\psi}{|\nabla\psi|}\,ds;
    $$

2. because the boundary integral is strictly positive on every regular closed streamline, $Q'(\psi) = 0$ and hence $\nabla q_0 = \mathbf{0}$ there. For every regular value of $\psi$ other than its value on $\Gamma$ the level set consists of such streamlines, and almost every value is regular (Sard). As $\nabla\psi \neq \mathbf{0}$ on a dense open set, $\nabla q_0$ vanishes on a dense subset of $D$ and by continuity everywhere, so $q_0$ is constant throughout $D$ (Prandtl–Batchelor homogenization);
3. more generally, for any exact solution $q \in C^2(\overline{D})$ of $J(\psi, q) = \kappa\,\nabla \cdot (K\,\nabla q)$ with $q = q_b$ constant on $\partial D$ and $\kappa > 0$, multiplying by $q - q_b$ and integrating over $D$ gives $\int_D (K\nabla q) \cdot \nabla q\,dx = 0$, so $q \equiv q_b$ identically in $D$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. B. Rhines and W. R. Young, *Homogenization of potential vorticity in planetary gyres*, J. Fluid Mech. 122 (1982), 347–367, [DOI:10.1017/s0022112082002250](https://doi.org/10.1017/s0022112082002250), Section 2, eqs. (2.1)–(2.7), pp. 349–353 (not read; unverified).
- G. K. Batchelor, *On steady laminar flow with closed streamlines at large Reynolds number*, J. Fluid Mech. 1(2) (1956), 177–190, [DOI:10.1017/s0022112056000123](https://doi.org/10.1017/s0022112056000123), Section 2, pp. 179–182 (not read; unverified).
- J. Pedlosky, *Ocean Circulation Theory*, Springer (1996), [DOI:10.1007/978-3-662-03204-6](https://doi.org/10.1007/978-3-662-03204-6), Section 3.6 (not read; unverified).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417), Section 20.5 (not read; unverified).
