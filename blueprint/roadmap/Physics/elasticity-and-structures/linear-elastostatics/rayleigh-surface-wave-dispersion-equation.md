# Rayleigh surface wave secular equation on an elastic half-space

Along a traction-free isotropic elastic half-space with bulk wave speeds $0 < c_S < c_P$, exponentially decaying coupled P–SV surface waves travel at speed $c_R \in (0, c_S)$ iff $\xi = c_R^2/c_S^2$ satisfies $(2 - \xi)^2 = 4\sqrt{1 - \xi}\sqrt{1 - \kappa^2\xi}$ ($\kappa = c_S/c_P$), which has a unique root in $(0, 1)$.

**Theorem (Rayleigh).** Consider a homogeneous isotropic elastic half-space $z \ge 0$ with mass density $\rho > 0$, Lamé constants $\mu > 0$ and $3\lambda + 2\mu > 0$, wave speeds $0 < c_S < c_P$, and speed ratio $\kappa = c_S / c_P \in (0, \sqrt{3}/2) \subset (0, 1)$. Seek a two-dimensional time-harmonic surface wave propagating along $x$ with wavenumber $k > 0$, phase speed $c_R \in (0, c_S)$, and potentials decaying exponentially as $z \to +\infty$:

$$
\phi(x, z, t) = A\,e^{-q_P z} e^{ik(x - c_R t)}, \qquad \psi_y(x, z, t) = B\,e^{-q_S z} e^{ik(x - c_R t)},
$$

where $q_P = k\sqrt{1 - c_R^2/c_P^2} > 0$ and $q_S = k\sqrt{1 - c_R^2/c_S^2} > 0$.

**1. Rayleigh secular equation.** A nontrivial pair $(A, B) \ne (0, 0)$ satisfies the traction-free surface boundary conditions $\sigma_{zz}(x, 0, t) = 0$ and $\sigma_{xz}(x, 0, t) = 0$ if and only if $\xi = c_R^2 / c_S^2 \in (0, 1)$ solves

$$
R(\xi) := (2 - \xi)^2 - 4\sqrt{1 - \xi}\sqrt{1 - \kappa^2\xi} = 0.
$$

**2. Existence, uniqueness, and nondispersive speed.** For every $\kappa \in (0, 1)$, $R$ has a **unique** root $\xi_R(\kappa) \in (0, 1)$. Consequently, the Rayleigh wave speed $c_R = c_S\sqrt{\xi_R(\kappa)}$ is strictly slower than the shear-wave speed ($0 < c_R < c_S < c_P$) and is independent of wavenumber $k$ (nondispersive). For a Poisson solid ($\lambda = \mu$, $\nu_P = 1/4$, $\kappa^2 = 1/3$), $\xi_R = 2 - 2/\sqrt{3} \approx 0.8453$, giving $c_R \approx 0.9194\,c_S$.

## Context

Landmark result of linear elastodynamics and seismology demonstrating how a free boundary couples longitudinal and shear potentials into an exponentially trapped, nondispersive surface wave.

## Depends on

- [Helmholtz decomposition of isotropic elastodynamic waves into P and S waves](helmholtz-p-and-s-wave-decomposition-in-elastodynamics.md)

## Proof depends on

- [Helmholtz decomposition of isotropic elastodynamic waves into P and S waves](helmholtz-p-and-s-wave-decomposition-in-elastodynamics.md)

## Expansion

Imposing $\sigma_{zz} = 0$ and $\sigma_{xz} = 0$ at $z = 0$ yields a homogeneous $2\times 2$ linear system whose determinant vanishes iff $(2 - \xi)^2 = 4\sqrt{1 - \xi}\sqrt{1 - \kappa^2\xi}$. To prove existence and uniqueness of a root in $(0, 1)$, observe that $R(0) = 0$, $R'(0) = 2(\kappa^2 - 1) < 0$, and $R(1) = 1 > 0$. Differentiating twice on $[0, 1)$ gives

$$
R''(\xi) = 2 + \frac{(1 - \kappa^2)^2}{\big((1 - \xi)(1 - \kappa^2\xi)\big)^{3/2}} > 2 > 0.
$$

Thus $R$ is strictly convex on $[0, 1]$ with $R(0) = 0$, $R'(0) < 0$, and $R(1) = 1 > 0$, forcing a unique root $\xi_R(\kappa) \in (0, 1)$ for every $\kappa \in (0, 1)$.

## Sources

- J. W. Strutt (Lord Rayleigh), "On Waves Propagated along the Plane Surface of an Elastic Solid", *Proceedings of the London Mathematical Society* s1-17, 4–11 (1885), [doi.org](https://doi.org/10.1112/plms/s1-17.1.4).
- J. D. Achenbach, *Wave Propagation in Elastic Solids* (North-Holland, 1973), Section 5.11, pp. 187–194, [ScienceDirect](https://doi.org/10.1016/B978-0-7204-0325-1.X5001-2).
- L. D. Landau and E. M. Lifshitz, *Theory of Elasticity*, 3rd ed. (Pergamon Press, 1986), Section 24, pp. 94–97.
