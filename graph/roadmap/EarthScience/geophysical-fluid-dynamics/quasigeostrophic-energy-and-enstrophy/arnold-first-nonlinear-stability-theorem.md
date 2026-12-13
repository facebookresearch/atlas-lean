# Arnol'd's first nonlinear stability theorem

A steady two-dimensional Euler or equivalent-barotropic quasigeostrophic flow whose streamfunction is a strictly increasing function of potential vorticity with uniformly bounded slope is Lyapunov stable to finite-amplitude perturbations in the combined energy–enstrophy norm.

Let $D \subset \mathbb{R}^2$ be a bounded, simply connected domain with smooth boundary $\partial D$, let $\kappa \ge 0$ be an inverse deformation radius, and let $h \in C^2(\overline{D}; \mathbb{R})$ represent beta-plane and topographic forcing. Consider classical solutions $\psi \in C^1([0, T); C^2(\overline{D}))$ of the equivalent-barotropic quasigeostrophic (or 2D Euler, when $\kappa = 0$ and $h \equiv 0$) equation

$$
\partial_t q + J(\psi, q) = 0, \qquad q = \Delta\psi - \kappa^2\psi + h,
$$

with $\psi = 0$ on $\partial D$, where $J(\psi, q) = \psi_x q_y - \psi_y q_x$. Let $(\Psi, Q)$ be a steady solution satisfying $\Psi = \Phi(Q)$ for a $C^1$ function $\Phi$ on an interval containing $Q(\overline{D})$. Write $\delta\psi = \psi - \Psi$, $\delta q = q - Q = (\Delta - \kappa^2)\delta\psi$, and define the perturbation energy and potential enstrophy

$$
E(\delta\psi) = \frac{1}{2}\int_D \left(|\nabla\delta\psi|^2 + \kappa^2(\delta\psi)^2\right) dx, \qquad Z(\delta q) = \frac{1}{2}\int_D (\delta q)^2\,dx.
$$

If there exist constants $0 < c \le C < \infty$ such that

$$
c \le \Phi'(q) \le C
$$

on the range of $Q$ (extended smoothly with the same bounds to $\mathbb{R}$), then for every classical solution $\psi$ on $[0, T)$ and every $t \in [0, T)$,

$$
E(\delta\psi(t)) + c\,Z(\delta q(t)) \le E(\delta\psi(0)) + C\,Z(\delta q(0)),
$$

so $(\Psi, Q)$ is nonlinearly Lyapunov stable in the $H^1 \times L^2$ norm of $(\delta\psi, \delta q)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. I. Arnold, *Conditions for nonlinear stability of stationary plane curvilinear flows of an ideal fluid*, Dokl. Akad. Nauk SSSR 162(5) (1965), 975–978; English transl. Soviet Math. Dokl. 6 (1965), 773–777.
- V. I. Arnold, *On an a priori estimate in the theory of hydrodynamical stability*, Izv. Vyssh. Uchebn. Zaved. Mat. 1966(5) (1966), 3–5; reprinted in *Vladimir I. Arnold — Collected Works*, Vol. 2, Springer (2014), pp. 29–31, [DOI:10.1007/978-3-642-31031-7_6](https://doi.org/10.1007/978-3-642-31031-7_6).
- D. D. Holm, J. E. Marsden, T. Ratiu, and A. Weinstein, *Nonlinear stability of fluid and plasma equilibria*, Phys. Rep. 123(1–2) (1985), 1–116, Section 3, pp. 18–26, [DOI:10.1016/0370-1573(85)90028-6](https://doi.org/10.1016/0370-1573(85)90028-6).
- V. I. Arnold and B. A. Khesin, *Topological Methods in Hydrodynamics*, Springer (1998), Chapter II, Section 4, Theorems 4.3–4.6, [DOI:10.1007/b97593](https://doi.org/10.1007/b97593).
