# Isotropic cosmological singularity

**Definition.** A spacetime has a conformally regular initial singularity when its metric is $g = \Omega(T)^2 \hat g$ for a metric $\hat g$ regular across a spacelike hypersurface $\{T = 0\}$ and a conformal factor $\Omega$ that vanishes there. With conditions on the matter flow added this is Goode and Wainwright's isotropic singularity, a precise form of Penrose's Weyl curvature hypothesis.

**Definition (conformally regular initial singularity).** A spacetime $(M, g)$ has one if there are a Lorentzian manifold $(\hat M, \hat g)$, a smooth function $T$ on $\hat M$, a number $b > 0$ and a function $\Omega : [0, b] \to [0, \infty)$ such that:

1. $M$ is the open set $\{0 < T < b\} \subset \hat M$, and on it $g = \Omega(T)^2 \hat g$;
2. $\hat g$ is of class $C^3$ on an open neighbourhood of $\Sigma = \{T = 0\}$, and $dT$ is timelike for $\hat g$ there, so $\Sigma$ is a spacelike hypersurface;
3. $\Omega$ is continuous on $[0, b]$ and of class $C^3$ on $(0, b]$, with $\Omega(0) = 0$ and $\Omega > 0$ on $(0, b]$.

Goode and Wainwright's isotropic singularity for a perfect-fluid model is this together with two further requirements: the fluid velocity, rescaled to unit length for $\hat g$, extends regularly to $\Sigma$, and a regularity condition on the limit of $\Omega \Omega''/(\Omega')^2$ as $T \to 0^{+}$. Pages that use matter models state which version they need.

## Depends on

None.

## Proof depends on

None.

## Expansion

This node is to be broken down. Its definition needs pages for: time-oriented Lorentzian manifolds, spacelike hypersurfaces and time functions; and, for the Goode–Wainwright version, perfect-fluid matter with its unit velocity field.

Example: the spatially flat ($k = 0$) dust Robertson–Walker model has $a(t) \propto t^{2/3}$ and conformal time $\tau \propto t^{1/3}$, so $g = c\,\tau^4(-d\tau^2 + \gamma_0)$ with $\Omega = \sqrt c\, \tau^2$ and the flat metric $\hat g = -d\tau^2 + \gamma_0$ regular through $\tau = 0$ ([Robertson–Walker spacetimes are conformally flat](flrw-conformally-flat.md)). Because the Weyl tensor with one index raised is conformally invariant, the Weyl curvature of $g$ is controlled by that of the regular metric $\hat g$ near $\Sigma$, while the Ricci curvature of $g$ diverges through $\Omega$; Goode and Wainwright show that under their conditions the Weyl curvature becomes negligible relative to the Ricci curvature as $T \to 0^{+}$. Tod studies existence and uniqueness of solutions with prescribed data on $\Sigma$ for several matter models. Penrose's Weyl curvature hypothesis, that the Big Bang of our universe was of this kind while final singularities are not, is a physical conjecture about the universe's initial state; this page only fixes the mathematical condition.

## Sources

- S. W. Goode and J. Wainwright, "Isotropic singularities in cosmological models", Classical and Quantum Gravity 2 (1985), 99–115. https://doi.org/10.1088/0264-9381/2/1/010
- K. P. Tod, "Isotropic cosmological singularities: other matter models", Classical and Quantum Gravity 20 (2003), 521–534. https://doi.org/10.1088/0264-9381/20/3/309
