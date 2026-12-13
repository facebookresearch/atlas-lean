# Cardiac eikonal-curvature wavefront relation

The eikonal-curvature equation models the normal propagation velocity of a curved electrical activation front in isotropic excitable cardiac tissue as the planar conduction velocity reduced proportionally to the front's signed curvature.

**Definition.** Let $\Gamma(t) \subset \mathbb{R}^2$ be a smooth evolving activation wavefront with unit normal $\mathbf{n}$ pointing into resting tissue, normal velocity $c_n$, and signed curvature $\kappa$ (taken positive when the front is convex toward resting tissue). Fix a planar front speed $c_0 > 0$ and an effective scalar tissue diffusivity $D > 0$ (arising from isotropic diffusion in the [monodomain equation](monodomain-reduction-equal-anisotropy.md)). The **eikonal-curvature relation** is the kinematic front equation

$$c_n = c_0 - D\,\kappa.$$

Writing the front locally as a level set $\{x : \psi(x) = t\}$ of an activation-time map $\psi$ with $|\nabla \psi| > 0$, the normal velocity is $c_n = 1/|\nabla \psi|$ and $\kappa = \operatorname{div}(\nabla \psi / |\nabla \psi|)$, yielding the curvature-regularized (degenerate elliptic) eikonal PDE

$$c_0\,|\nabla \psi| - D\,|\nabla \psi|\,\operatorname{div}\Bigl(\frac{\nabla \psi}{|\nabla \psi|}\Bigr) = 1.$$

The positive quantity $\kappa_c = c_0 / D$ is the **critical curvature** at which $c_n = 0$.

## Depends on

- [Monodomain reduction under equal anisotropy ratio](monodomain-reduction-equal-anisotropy.md)

## Proof depends on

None.

## Sources

- J. P. Keener, "A geometrical theory for spiral waves in excitable media", *SIAM Journal on Applied Mathematics* 46(6) (1986), 1039–1056 (eikonal-curvature equation $c_n = c_0 - D\kappa$), <https://doi.org/10.1137/0146062>.
- P. Colli Franzone, L. F. Pavarino, and S. Scacchi, *Mathematical Cardiac Electrophysiology*, MS&A 13, Springer (2014), Chapter 2 (eikonal-curvature equation), <https://doi.org/10.1007/978-3-319-04801-7>.
