# Shigesada–Kawasaki–Teramoto (SKT) cross-diffusion spatial segregation theorem

This node covers the Shigesada–Kawasaki–Teramoto (SKT) cross-diffusion competition system (1979) and the rigorous spatial-segregation / non-constant-equilibrium theorems of Y. Lou and W.-M. Ni (1996, 1999). Consider two competing species $u, v \ge 0$ on a bounded smooth domain $\Omega \subset \mathbb{R}^d$ with Neumann boundary conditions:

$$
\partial_t u = \Delta\bigl((d_1 + \rho_{11} u + \rho_{12} v) u\bigr) + u(a_1 - b_1 u - c_1 v),
$$

$$
\partial_t v = \Delta\bigl((d_2 + \rho_{21} u + \rho_{22} v) v\bigr) + v(a_2 - b_2 u - c_2 v).
$$

Whereas with pure linear self-diffusion ($\rho_{ij} = 0$) a weak-competition Lotka–Volterra system on a convex Neumann domain has only the spatially homogeneous coexistence steady state (no Turing instability), Lou and Ni proved that strong interspecific cross-diffusion ($\rho_{12} \to \infty$) destabilizes the constant equilibrium and generates non-constant, spatially segregated positive steady-state solutions via shadow-system and Leray–Schauder degree bifurcation analysis.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the SKT quasilinear parabolic cross-diffusion system on $\Omega$ with zero-flux boundary conditions and baseline non-existence of non-constant steady states when $\rho_{ij} = 0$ on convex domains.
2. Linearized cross-diffusion instability criterion at the positive constant equilibrium $(u^*, v^*)$ showing destabilization for sufficiently large $\rho_{12}$.
3. A priori bounds and Lou–Ni existence theorem for non-constant spatially segregated steady states in the large cross-diffusion limit $\rho_{12} \to \infty$.

## Sources

- N. Shigesada, K. Kawasaki, and E. Teramoto, "Spatial segregation of interacting species", *Journal of Theoretical Biology* 79 (1979), 83–99.
- Y. Lou and W.-M. Ni, "Diffusion, self-diffusion and cross-diffusion", *Journal of Differential Equations* 131 (1996), 79–131.
- Y. Lou and W.-M. Ni, "Diffusion vs cross-diffusion: an elliptic approach", *Journal of Differential Equations* 154 (1999), 157–190.
