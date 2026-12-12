# Dockery–Hutson–Mischaikow–Pernarowski evolution of slow dispersal theorem

This node covers the theorem of J. Dockery, V. Hutson, K. Mischaikow, and M. Pernarowski (1998) proving that in a spatially heterogeneous yet temporally constant environment, slower random dispersal unconditionally outcompetes faster dispersal. Consider two phenotypes $u(t, x), v(t, x) \ge 0$ on a bounded connected smooth domain $\Omega \subset \mathbb{R}^d$ with zero-flux (Neumann) boundary conditions $\partial_\nu u = \partial_\nu v = 0$ on $\partial\Omega$, sharing the same non-constant spatially varying intrinsic growth rate $m(x)$ (with $\int_\Omega m(x)\,dx > 0$) and differing only in their diffusion rates $0 < d_1 < d_2$:

$$
\partial_t u = d_1 \Delta u + u\bigl(m(x) - u - v\bigr), \qquad \partial_t v = d_2 \Delta v + v\bigl(m(x) - u - v\bigr).
$$

Dockery et al. proved that the semi-trivial equilibrium $(u^*, 0)$ (where $u^* > 0$ is the unique positive steady state for diffusivity $d_1$) is globally asymptotically stable for all initial data with $u(0, \cdot) \not\equiv 0$: the slower diffuser always drives the faster diffuser to extinction, and the principal eigenvalue of $-d\Delta - m(x)$ is strictly increasing in $d > 0$ whenever $m$ is non-constant.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Variational characterization of the principal Neumann eigenvalue $\sigma_1(d, m)$ of $-d\Delta - m(x)$ and proof that $d \mapsto \sigma_1(d, m)$ is strictly increasing for non-constant $m(x)$.
2. Linear instability of $(0, v^*)$ and non-existence of any positive coexistence steady state $(u, v) > (0, 0)$ when $d_1 < d_2$ (by integrating $u/v$ / principal-eigenvalue comparison).
3. Application of competitive monotone-semiflow theory to conclude global asymptotic stability of $(u^*, 0)$.

## Sources

- J. Dockery, V. Hutson, K. Mischaikow, and M. Pernarowski, "The evolution of slow dispersal rates: a reaction diffusion model", *Journal of Mathematical Biology* 37 (1998), 61–83.
- R. S. Cantrell and C. Cosner, *Spatial Ecology via Reaction-Diffusion Equations*, Wiley, Chichester, 2003, Chapter 5.
