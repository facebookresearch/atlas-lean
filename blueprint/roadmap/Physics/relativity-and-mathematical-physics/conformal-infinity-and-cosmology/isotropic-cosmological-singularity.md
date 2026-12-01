# Isotropic cosmological singularity

**Definition.** A spacetime has a conformally regular initial singularity when its metric is $g = \Omega(T)^2 \hat g$, where $T$ is a cosmic time function of a larger spacetime $(\hat M, \hat g)$, $\hat g$ is regular across the level set $\{T = 0\}$, and the conformal factor $\Omega$ vanishes there. Goode and Wainwright's isotropic singularity, as amended by Scott, also imposes a limit on $\Omega$; fluid regularity is a separate condition on a chosen flow.

**Definition (conformally regular initial singularity).** A spacetime $(M, g)$ has one if there are a time-oriented Lorentzian manifold $(\hat M, \hat g)$, a smooth cosmic time function $T$ on $\hat M$ (a smooth function strictly increasing along every nonconstant future-directed causal curve of $(\hat M, \hat g)$), a number $b > 0$ and a conformal factor $\Omega(T)$ defined for the positive values of $T$ on $M$ and on $[0,b]$, such that:

1. $M$ is the open submanifold $\{T > 0\}\subset\hat M$, and on $M$ one has $g=\Omega(T)^2\hat g$ with $\Omega(T)>0$;
2. $\hat g$ is nondegenerate and at least $C^3$ on an open neighbourhood of the level set $\Sigma = \{T = 0\}$;
3. $\Omega$ is continuous on $[0, b]$ and of class $C^3$ on $(0, b]$, with $\Omega(0) = 0$ and $\Omega > 0$ on $(0, b]$.

The cosmic-time requirement is global: it constrains $T$ on all of $\hat M$, and by a theorem of Hawking and Ellis such a $T$ exists exactly when $(\hat M, \hat g)$ is stably causal. Items 2 and 3 are local conditions near $\Sigma$. The condition that $dT$ be timelike for $\hat g$ near $\Sigma$, which makes $\Sigma$ a smooth spacelike hypersurface, is a further local condition that this definition does not impose; pages that need it state it.

Goode and Wainwright's isotropic singularity, in the form amended by Scott, is this together with the requirement that the limit $\lambda = \lim_{T \to 0^{+}} \Omega \Omega''/(\Omega')^2$ exists with $\lambda \neq 1$. A unit timelike fluid congruence $u$ in $M$ is called **regular at the singularity** if the rescaled flow $\hat u = \Omega u$, which is unit for $\hat g$, extends to a field of class at least $C^3$ on an open neighbourhood of $\Sigma$ in $\hat M$. Orthogonality of $\hat u$ to $\Sigma$ is an additional condition, not part of that regularity requirement.

## Depends on

None.

## Proof depends on

None.

## Expansion

Restricting to $\{T<b\}$ gives a local slab $0<T<b$ near $\Sigma$. The regularity and one-sided limit can be checked there, but data on the slab alone do not make $T$ a cosmic time function on a specified larger spacetime. This node is to be broken down. Its definition needs pages for: time-oriented Lorentzian manifolds, causal curves, cosmic time functions and stable causality, and spacelike hypersurfaces; and, for the Goode–Wainwright version, cosmological matter flows with their unit velocity field.

Example: the spatially flat ($k = 0$) dust Robertson–Walker model has $a(t) \propto t^{2/3}$ and conformal time $\tau \propto t^{1/3}$, so $g = c\,\tau^4(-d\tau^2 + \gamma_0)$ with $\Omega = \sqrt c\, \tau^2$ and the flat metric $\hat g = -d\tau^2 + \gamma_0$ regular through $\tau = 0$ ([Robertson–Walker spacetimes are conformally flat](flrw-conformally-flat.md)). Here $T = \tau$ is a cosmic time function on all of Minkowski space, $\lambda = 1/2$, and the dust flow rescales to $\hat u = \partial_\tau$. For a flow regular at and orthogonal to the singularity, Höhn and Scott give the limiting ratio $C_{abcd}C^{abcd}/(R_{ef}R^{ef})\to0$ in Eq. (1.2). Penrose's Weyl curvature hypothesis, that the Big Bang of our universe was of this kind while final singularities are not, is a physical conjecture about the universe's initial state; this page only fixes the mathematical condition.

## Sources

- S. W. Goode and J. Wainwright, "Isotropic singularities in cosmological models", Classical and Quantum Gravity 2 (1985), 99–115. https://doi.org/10.1088/0264-9381/2/1/010
- K. P. Tod, "Isotropic cosmological singularities: other matter models", Classical and Quantum Gravity 20 (2003), 521–534. https://doi.org/10.1088/0264-9381/20/3/309
- P. A. Höhn and S. M. Scott, "Encoding cosmological futures with conformal structures", Classical and Quantum Gravity 26 (2009), 035019; arXiv:1001.2928v1, Section 1: Definition 1 with footnotes 2 and 3 (the amended definition, with a smooth cosmic time function on the unphysical spacetime, and the equivalence with stable causality), Definition 2(a) (the regular fluid flow) and eq. (1.2) (the Weyl-to-Ricci ratio tends to zero). https://doi.org/10.1088/0264-9381/26/3/035019
- S. M. Scott and G. Ericksson, "Cosmological models with isotropic singularities", in M. Rainer and H.-J. Schmidt (eds.), *Proceedings of the International Seminar on Mathematical Cosmology, Potsdam 1998*, World Scientific, Singapore, 123–132; arXiv:gr-qc/9812022v1, Definitions 1 and 2. https://arxiv.org/abs/gr-qc/9812022v1
