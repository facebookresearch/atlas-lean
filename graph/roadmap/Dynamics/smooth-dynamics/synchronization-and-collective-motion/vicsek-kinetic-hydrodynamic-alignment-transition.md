# Kinetic and hydrodynamic alignment transition in the Vicsek model

In the continuous-time noisy Vicsek alignment model, the mean-field kinetic Fokker–Planck equation exhibits a sharp phase transition at a critical noise-to-coupling threshold: the isotropic equilibrium is stable above threshold and bifurcates to a family of von Mises polar ordered equilibria below threshold, while hydrodynamic rescaling yields the Degond–Motsch self-organized hydrodynamics PDE.

## Statement

Consider the continuous-time noisy Vicsek particle system in $\mathbb{R}^d$ ($d \ge 2$) with constant speed $c > 0$, unit velocities $\omega_i \in \mathbb{S}^{d-1}$, alignment rate $\nu > 0$, rotational Brownian diffusion $D > 0$, and normalized interaction kernel $K$, whose mean-field limit $f(x, \omega, t)$ solves the **Vicsek–Fokker–Planck kinetic equation**

$$
\partial_t f + c\, \omega \cdot \nabla_x f + \nu\, \nabla_\omega \cdot \bigl((I - \omega \otimes \omega) J_f\, f\bigr) = D\, \Delta_\omega f,
$$

where $J_f(x, t) = \int K(x - y) \omega' f(y, \omega', t)\, dy\, d\omega'$ is the local flux vector and $\Delta_\omega$ is the Laplace–Beltrami operator on $\mathbb{S}^{d-1}$.

1. (**Spatially homogeneous phase transition.**) For spatially homogeneous probability densities $f(\omega, t)$ on $\mathbb{S}^{d-1}$ with normalized flux $J_f = \int_{\mathbb{S}^{d-1}} \omega f(\omega)\, d\omega$ and ratio $\kappa = \nu / D > 0$, there is a dimension-dependent critical threshold $\kappa_c = d$ (so $D_c = \nu / d$):
   - For $\kappa \le d$, the uniform isotropic density $f_0 \equiv |\mathbb{S}^{d-1}|^{-1}$ is the unique stationary solution and is globally asymptotically stable.
   - For $\kappa > d$, $f_0$ is unstable and a sphere of nontrivial polar ordered **von Mises–Fisher equilibria** proportional to $\exp(\kappa |J^*|\, \omega \cdot \Omega)$ ($\Omega \in \mathbb{S}^{d-1}$, $|J^*| > 0$) emerges and attracts all non-isotropic initial data with nonzero mean orientation.

2. (**Hydrodynamic scaling limit.**) Under hyperbolic space-time rescaling $(x, t) \mapsto (\varepsilon^{-1} x, \varepsilon^{-1} t)$ with strong local alignment ($\varepsilon \to 0$), solutions close to local von Mises–Fisher equilibria converge formally to macroscopic hydrodynamic PDEs for density $\rho(x, t)$ and orientation $\Omega(x, t) \in \mathbb{S}^{d-1}$: the Degond–Frouvelle–Liu system for the unnormalized flux $J_f$ above, and the Degond–Motsch self-organized hydrodynamics (SOH) system when alignment uses the normalized direction $\Omega_f = J_f / |J_f|$.

## Expansion

- **Propagation of chaos:** Establish convergence of the empirical measure of the continuous-time stochastic Vicsek system to the unnormalized-flux kinetic equation under explicit kernel and initial-law hypotheses.
- **Free energy and stationary states:** The free-energy identity and LaSalle argument provide the Lyapunov step. Prove that a smooth nonnegative probability density $g$ has zero dissipation exactly when $g(\omega)=\exp((C+\omega\cdot J[g])/\sigma)$ for some real constant $C$, without assuming strict positivity in advance. Relate this criterion to all stationary solutions in the intended solution class, derive the scalar von Mises–Fisher moment equation, and analyze its roots to prove the threshold $\kappa_c=d$ and uniqueness of the positive concentration when $\kappa>d$.
- **Nonlinear stability and convergence rates:** Establish the smoothing and uniform regularity bounds for the initial-data class. LaSalle attraction to a set does not select a limiting orientation or give a rate. Prove convergence to an individual polar equilibrium for $\kappa>d$ with nonzero initial flux and convergence to the uniform distribution for $\kappa\le d$. Account separately for zero initial flux, where the equation reduces to spherical heat flow. Establish exponential convergence in $L^2$ away from criticality and its Wasserstein consequences; at $\kappa=d$ with nonzero initial flux, use the critical algebraic rate rather than a blanket exponential claim.
- **Hydrodynamic closure and generalized collision invariants:** Derive the nonconservative Degond–Motsch orientation equation using generalized collision invariants and distinguish it from the unnormalized-flux macroscopic limit. Establish local-in-time strong-solution convergence as $\varepsilon\to0$ under explicit hypotheses; the formal closure does not establish this convergence.

## Depends on

- [Vicsek self-propelled particle model](vicsek-self-propelled-particle-model.md)
- [Mean-field Kuramoto critical coupling and square-root onset](mean-field-kuramoto-critical-coupling.md)

## Proof depends on


- [Vicsek self-propelled particle model](vicsek-self-propelled-particle-model.md)
- [Mean-field Kuramoto critical coupling and square-root onset](mean-field-kuramoto-critical-coupling.md)
- [Dipolar Onsager free energy on the sphere](../lasalle-s-invariance-principle/dipolar-onsager-free-energy.md)
- [Dipolar free-energy dissipation functional](../lasalle-s-invariance-principle/dipolar-free-energy-dissipation-functional.md)
- [Free-energy dissipation for homogeneous dipolar alignment](../lasalle-s-invariance-principle/dipolar-free-energy-dissipation.md)
- [LaSalle attraction for the homogeneous dipolar equation](../lasalle-s-invariance-principle/dipolar-lasalle-attraction.md)

## Sources

- P. Degond and S. Motsch, ["Continuum limit of self-driven particles with orientation interaction"](https://doi.org/10.1142/S0218202508003005), *Mathematical Models and Methods in Applied Sciences* 18 (2008), Suppl. 1, 1193–1215, Theorem 3.1.
- A. Frouvelle and J.-G. Liu, ["Dynamics in a kinetic model of oriented particles with phase transition"](https://doi.org/10.1137/110823912), *SIAM Journal on Mathematical Analysis* 44 (2012), no. 2, 791–826 (global convergence for $\kappa \le d$ and polar attraction for $\kappa > d$).
- P. Degond, A. Frouvelle, and J.-G. Liu, ["Macroscopic limits and phase transition in a system of self-propelled particles"](https://doi.org/10.1007/s00332-012-9157-y), *Journal of Nonlinear Science* 23 (2013), no. 3, 427–456.
- P. Degond, A. Frouvelle, and J.-G. Liu, ["Phase transitions, hysteresis, and hyperbolicity for self-organized alignment dynamics"](https://doi.org/10.1007/s00205-014-0800-7), *Archive for Rational Mechanics and Analysis* 216 (2015), 63–115.
- F. Bolley, J. A. Cañizo, and J. A. Carrillo, ["Mean-field limit for the stochastic Vicsek model"](https://doi.org/10.1016/j.aml.2011.09.011), *Applied Mathematics Letters* 25 (2012), no. 3, 339–343.
