# No compact achronal hypersurface with a non-compact Cauchy hypersurface

**Theorem.** A connected spacetime with a non-compact Cauchy hypersurface contains no nonempty compact achronal topological hypersurface.

Setting. $(M, g, T)$ is a [spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md) of dimension $n$, with [achronal sets](../lorentzian-geometry-and-causal-structure/achronal-sets.md) and [Cauchy hypersurfaces](../lorentzian-geometry-and-causal-structure/cauchy-hypersurfaces.md) as defined there; a spacetime with a Cauchy hypersurface is globally hyperbolic, and any two of its Cauchy hypersurfaces are homeomorphic, so whether one of them is compact does not depend on the choice. A topological hypersurface is a subset that is a topological submanifold of $M$ of dimension $n - 1$ without boundary (a $C^0$ hypersurface).

If $M$ has a non-compact Cauchy hypersurface $\Sigma$, then every nonempty achronal topological hypersurface $H \subseteq M$ is non-compact.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Achronal sets](../lorentzian-geometry-and-causal-structure/achronal-sets.md)
- [Cauchy hypersurfaces](../lorentzian-geometry-and-causal-structure/cauchy-hypersurfaces.md)

## Proof depends on

None.

## Expansion

This node is to be broken down: its proof uses results that a good expansion states on pages of their own: Geroch's theorem that a spacetime with a Cauchy hypersurface is globally hyperbolic and conversely, and the splitting along a timelike vector field below.

The proof projects $H$ onto $\Sigma$. Fix a future-directed timelike vector field $V$ on $M$. Its maximal integral curves are inextendible timelike curves, so each meets $\Sigma$, exactly once since $\Sigma$ is achronal, and meets $H$ at most once since $H$ is achronal. After rescaling $V$ so that the parameter of every integral curve runs over all of $\mathbb{R}$, following integral curves gives a homeomorphism $M \cong \mathbb{R} \times \Sigma$, so $\Sigma$ is connected and the map $\varphi \colon H \to \Sigma$ sending a point to the point of $\Sigma$ on its integral curve is continuous and injective. If $H$ were compact, $\varphi(H)$ would be closed in $\Sigma$; it is open by Brouwer's invariance of domain, since $H$ and $\Sigma$ are topological manifolds of dimension $n - 1$ without boundary. So $\varphi(H) = \Sigma$, and $\Sigma$ would be compact. Galloway proves the same conclusion differently: a compact achronal $C^0$ hypersurface of a globally hyperbolic spacetime is a Cauchy hypersurface, hence homeomorphic to $\Sigma$.

This is the last step of the [Penrose singularity theorem](penrose-singularity-theorem.md), applied to the boundary of the future of a closed trapped surface.

## Sources

- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 3.2 (the flow along a timelike vector field normalized by a Euclidean metric, the map from an achronal set into a Cauchy hypersurface, $M = S \times \mathbb{R}$, and the conclusion that if $S$ is non-compact and connected, an achronal codimension-one submanifold cannot be compact). https://doi.org/10.1103/RevModPhys.92.045004
- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014: Definition 4.2 (Cauchy surface), Theorem 4.6 and Corollary 5.6 (Geroch: global hyperbolicity is equivalent to having a Cauchy surface), Proposition 4.7 (splitting $M \approx \mathbb{R} \times S$; any two Cauchy surfaces are homeomorphic) and Proposition 4.8 (a compact achronal $C^0$ hypersurface of a globally hyperbolic spacetime is a Cauchy surface). Spacetimes there are connected and time-oriented. https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
