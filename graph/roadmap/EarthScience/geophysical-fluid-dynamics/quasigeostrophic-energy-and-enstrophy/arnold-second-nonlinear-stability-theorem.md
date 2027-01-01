# Arnol'd's second nonlinear stability theorem

Holm, Marsden, Ratiu and Weinstein (1985), McIntyre and Shepherd (1987) and Arnold and Khesin (1998) state that a steady two-dimensional Euler or equivalent-barotropic quasigeostrophic flow whose streamfunction is a strictly decreasing function of potential vorticity is Lyapunov stable to finite-amplitude perturbations in the potential-enstrophy norm whenever the magnitude of the slope exceeds the inverse of the principal Dirichlet eigenvalue of the shifted Laplacian.

Let $D \subset \mathbb{R}^2$ be a bounded, simply connected domain with smooth boundary $\partial D$, let $\lambda_1 > 0$ be the smallest Dirichlet eigenvalue of $-\Delta$ on $D$, let $\kappa \ge 0$, and let $h \in C^1(\overline{D}; \mathbb{R})$. Consider classical solutions $\psi \in C^1([0, T); C^2(\overline{D}))$ of

$$
\partial_t q + J(\psi, q) = 0, \qquad q = \Delta\psi - \kappa^2\psi + h,
$$

with $\psi = 0$ on $\partial D$, and let $(\Psi, Q)$ be a steady solution with $\Psi \in C^2(\overline{D})$, $\Psi = 0$ on $\partial D$, $Q = \Delta\Psi - \kappa^2\Psi + h$, and $\Psi = \Phi(Q)$ on $\overline{D}$ for a function $\Phi \in C^1(\mathbb{R})$. Write $\delta\psi = \psi - \Psi$, $\delta q = q - Q$, $E(\delta\psi) = \frac{1}{2}\int_D (|\nabla\delta\psi|^2 + \kappa^2(\delta\psi)^2)\,dx$ and $Z(\delta q) = \frac{1}{2}\int_D (\delta q)^2\,dx$.

Holm, Marsden, Ratiu and Weinstein (1985, Section 3, pp. 18–26), McIntyre and Shepherd (1987, Section 5, pp. 545–552) and Arnold and Khesin (1998, Chapter II, Section 4, Theorem 4.3) state that if there are constants $c$ and $C$ with

$$
(\lambda_1 + \kappa^2)^{-1} < c \le -\Phi'(s) \le C \quad \text{for every } s \in \mathbb{R},
$$

then for every classical solution $\psi$ on $[0, T)$ and every $t \in [0, T)$,

$$
\left(c - (\lambda_1 + \kappa^2)^{-1}\right) Z(\delta q(t)) \le C\,Z(\delta q(0)),
$$

so $(\Psi, Q)$ is nonlinearly Lyapunov stable in the $L^2$ norm of $\delta q$.

## Remarks

- McIntyre and Shepherd (1987, Section 5, pp. 545–552) state the sharper bound behind the theorem, $\left(c - (\lambda_1 + \kappa^2)^{-1}\right) Z(\delta q(t)) \le C\,Z(\delta q(0)) - E(\delta\psi(0))$, and with the Poincaré inequality $E(\delta\psi) \le (\lambda_1 + \kappa^2)^{-1} Z(\delta q)$ the theorem bounds the $H^1$ norm of $\delta\psi(t)$ by a constant times the $L^2$ norm of $\delta q(0)$.
- Holm, Marsden, Ratiu and Weinstein (1985, Section 3, pp. 18–26) and Arnold and Khesin (1998, Chapter II, Section 4) attribute the theorem to V. I. Arnold, *On an a priori estimate in the theory of hydrodynamical stability*, Izv. Vyssh. Uchebn. Zaved. Mat. 1966(5) (1966), 3–5, reprinted in *Vladimir I. Arnold: Collected Works*, Vol. 2, Springer (2014), 29–31, [DOI:10.1007/978-3-642-31031-7_6](https://doi.org/10.1007/978-3-642-31031-7_6). This short note is not listed under Sources, since no locator within it has been checked.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. D. Holm, J. E. Marsden, T. Ratiu, and A. Weinstein, *Nonlinear stability of fluid and plasma equilibria*, Phys. Rep. 123(1–2) (1985), 1–116, [DOI:10.1016/0370-1573(85)90028-6](https://doi.org/10.1016/0370-1573(85)90028-6), Section 3, pp. 18–26 (not read; unverified).
- M. E. McIntyre and T. G. Shepherd, *An exact local conservation theorem for finite-amplitude disturbances to non-parallel shear flows, with remarks on Hamiltonian structure and on Arnol'd's stability theorems*, J. Fluid Mech. 181 (1987), 527–565, [DOI:10.1017/s0022112087002209](https://doi.org/10.1017/s0022112087002209), Section 5, pp. 545–552 (not read; unverified).
- V. I. Arnold and B. A. Khesin, *Topological Methods in Hydrodynamics*, Springer (1998), [DOI:10.1007/b97593](https://doi.org/10.1007/b97593), Chapter II, Section 4, Theorem 4.3 (not read; unverified).
