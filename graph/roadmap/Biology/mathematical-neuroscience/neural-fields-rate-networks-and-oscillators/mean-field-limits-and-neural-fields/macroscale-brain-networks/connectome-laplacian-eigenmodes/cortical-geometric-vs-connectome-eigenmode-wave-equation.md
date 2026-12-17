# Damped cortical wave equation and Laplace–Beltrami geometric eigenmodes

Expanding the damped Robinson neural-field wave equation on a closed cortical surface manifold in Laplace–Beltrami geometric eigenmodes decouples macroscale cortical activity into independent damped harmonic oscillator modes governed by an explicit dispersion relation.

**Theorem.** Let $(M, g)$ be a smooth connected closed Riemannian $2$-manifold modeling one cortical hemisphere, with nonnegative Laplace–Beltrami operator $-\Delta_M$ having discrete orthonormal eigenbasis $\{\psi_k\}_{k \ge 0}$ and eigenvalues $0 = \mu_0 < \mu_1 \le \mu_2 \le \dots \to \infty$. Consider the damped cortical neural-field wave equation with axonal damping rate $\gamma > 0$, axonal conduction speed $v > 0$, and external drive $Q(r, t)$:

$$
\left(\frac{\partial^2}{\partial t^2} + 2\gamma\frac{\partial}{\partial t} + \gamma^2 - v^2\Delta_M\right)\phi(r, t) = \gamma^2 Q(r, t).
$$

Expanding $\phi(r, t) = \sum_{k \ge 0} a_k(t)\psi_k(r)$ and $Q(r, t) = \sum_{k \ge 0} q_k(t)\psi_k(r)$ decouples the PDE into independent damped oscillator ODEs

$$
\ddot{a}_k(t) + 2\gamma\dot{a}_k(t) + (\gamma^2 + v^2\mu_k)a_k(t) = \gamma^2 q_k(t),
$$

with temporal transfer function $H_k(\omega) = \gamma^2 / [(\gamma + i\omega)^2 + v^2\mu_k]$, characteristic poles $-\gamma \pm i v\sqrt{\mu_k}$, and positive amplitude resonance peak at $\omega_k^{\mathrm{res}} = \sqrt{v^2\mu_k - \gamma^2}$ whenever $v^2\mu_k > \gamma^2$ (otherwise $|H_k(\omega)|$ peaks at $\omega = 0$).

## Depends on


- [Geometric eigenmode of a cortical surface](cortical-geometric-eigenmode.md)
- [Projection coefficient of a cortical geometric eigenmode](cortical-modal-projection-coefficient.md)

## Proof depends on

None.

## Expansion

1. Formulate the weak and strong Sobolev spaces $H^1(M)$ and $H^2(M)$ on a closed Riemannian surface, and establish the discrete orthonormal spectral decomposition of $-\Delta_M$.
2. Prove existence, uniqueness, and modal decoupling for the damped hyperbolic equation by Galerkin projection onto the geometric eigenmodes and energy estimates.
3. Derive the stationary spatiotemporal power spectrum under white-noise subcortical drive $Q$. Formulate convergence of the surface mesh Laplacian's eigenvalues and eigenspaces to their continuum counterparts under mesh refinement, and specify how the geometric modes are compared with tractography connectome eigenmodes.

## Sources

- P. A. Robinson, C. J. Rennie, and J. J. Wright, "Propagation and stability of waves of electrical activity in the cerebral cortex," *Physical Review E* 56(1) (1997), 826–840. <https://doi.org/10.1103/PhysRevE.56.826>
- J. C. Pang, K. M. Aquino, M. Oldehinkel, P. A. Robinson, B. D. Fulcher, M. Breakspear, and A. Fornito, "Geometric constraints on human brain function," *Nature* 618 (2023), 566–574. <https://doi.org/10.1038/s41586-023-06098-1>
