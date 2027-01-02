# Arnol'd's first nonlinear stability theorem

Holm, Marsden, Ratiu and Weinstein (1985) and Arnold and Khesin (1998) state that a steady two-dimensional Euler or equivalent-barotropic quasigeostrophic flow whose streamfunction is a strictly increasing function of potential vorticity with slope bounded above and bounded away from zero is Lyapunov stable to finite-amplitude perturbations in the combined energy–enstrophy norm.

Let $D \subset \mathbb{R}^2$ be a bounded, simply connected domain with smooth boundary $\partial D$, let $\kappa \ge 0$ be an inverse deformation radius, and let $h \in C^1(\overline{D}; \mathbb{R})$ represent beta-plane and topographic forcing. Consider classical solutions $\psi \in C^1([0, T); C^2(\overline{D}))$ of the equivalent-barotropic quasigeostrophic (or 2D Euler, when $\kappa = 0$ and $h \equiv 0$) equation

$$
\partial_t q + J(\psi, q) = 0, \qquad q = \Delta\psi - \kappa^2\psi + h,
$$

with $\psi = 0$ on $\partial D$, where $J(\psi, q) = \psi_x q_y - \psi_y q_x$. Let $(\Psi, Q)$ be a steady solution with $\Psi \in C^2(\overline{D})$, $\Psi = 0$ on $\partial D$, $Q = \Delta\Psi - \kappa^2\Psi + h$, and $\Psi = \Phi(Q)$ on $\overline{D}$ for a function $\Phi \in C^1(\mathbb{R})$. Write $\delta\psi = \psi - \Psi$, $\delta q = q - Q = (\Delta - \kappa^2)\delta\psi$, and define the perturbation energy and potential enstrophy

$$
E(\delta\psi) = \frac{1}{2}\int_D \left(|\nabla\delta\psi|^2 + \kappa^2(\delta\psi)^2\right) dx, \qquad Z(\delta q) = \frac{1}{2}\int_D (\delta q)^2\,dx.
$$

Holm, Marsden, Ratiu and Weinstein (1985, Section 3, pp. 18–26) and Arnold and Khesin (1998, Chapter II, Section 4, Theorems 4.3–4.6) state that if there are constants $0 < c \le C < \infty$ with

$$
c \le \Phi'(s) \le C \quad \text{for every } s \in \mathbb{R},
$$

then for every classical solution $\psi$ on $[0, T)$ and every $t \in [0, T)$,

$$
E(\delta\psi(t)) + c\,Z(\delta q(t)) \le E(\delta\psi(0)) + C\,Z(\delta q(0)),
$$

so $(\Psi, Q)$ is nonlinearly Lyapunov stable in the $H^1 \times L^2$ norm of $(\delta\psi, \delta q)$.

## Remarks

- Holm, Marsden, Ratiu and Weinstein (1985, Section 3, pp. 18–26) and Arnold and Khesin (1998, Chapter II, Section 4) attribute the theorem to V. I. Arnold, *Conditions for nonlinear stability of stationary plane curvilinear flows of an ideal fluid*, Dokl. Akad. Nauk SSSR 162(5) (1965), 975–978 (English transl. Soviet Math. Dokl. 6 (1965), 773–777), and V. I. Arnold, *On an a priori estimate in the theory of hydrodynamical stability*, Izv. Vyssh. Uchebn. Zaved. Mat. 1966(5) (1966), 3–5. These two short notes are not listed under Sources, since no locator within them has been checked.
- A function $\Phi$ of class $C^1$ on a compact interval containing $Q(\overline{D})$, with $c \le \Phi' \le C$ there, extends to a function of class $C^1$ on $\mathbb{R}$ with the same bounds (continue it affinely with the endpoint slopes), so bounds on the range of $Q$ suffice.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. D. Holm, J. E. Marsden, T. Ratiu, and A. Weinstein, *Nonlinear stability of fluid and plasma equilibria*, Phys. Rep. 123(1–2) (1985), 1–116, [DOI:10.1016/0370-1573(85)90028-6](https://doi.org/10.1016/0370-1573(85)90028-6), Section 3, pp. 18–26 (not read; unverified).
- V. I. Arnold and B. A. Khesin, *Topological Methods in Hydrodynamics*, Springer (1998), [DOI:10.1007/b97593](https://doi.org/10.1007/b97593), Chapter II, Section 4, Theorems 4.3–4.6 (not read; unverified).
