# Smooth CR data extend to an inner neighborhood of the boundary

**Lemma (boundary-neighborhood step in Lebl, Corollary 3.4.2).** Let $D\subseteq\mathbb C^n$ be a bounded strongly convex domain with smooth boundary, where $n\ge 2$, and let $f:\partial D\to\mathbb C$ be a smooth CR function. There is a compact set $K\subset D$ and a continuous function $g:\overline D\setminus K\to\mathbb C$ that is holomorphic on $D\setminus K$ and equals $f$ on $\partial D$.

## Depends on

- [Has Smooth Boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md) and [Real Hessian](../../complex-hessian/real-hessian.md): strong convexity uses positivity of the real Hessian of an interior-negative defining function on nonzero real boundary tangent vectors.
- [Bar Deriv Along](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): for the boundary data, the CR condition is imposed on the tangential differential in directions $X$ for which both $X$ and $iX$ are tangent to $\partial D$.

## Proof depends on

- [One-sided Lewy extension of smooth CR data](one-sided-extension-by-levi-sign.md): strong convexity gives a positive definite Levi form on the complex tangent. Since $n\ge 2$, that tangent has positive complex dimension, so there is a positive Levi eigenvalue and Lewy's theorem gives an inward extension near each boundary point.
- [Uniqueness from a relatively open patch of a smooth boundary](uniqueness-from-an-open-boundary-patch.md): restrict the local extensions to a finite cover by shrunk pieces of the same inward collar, so overlaps lie over common boundary patches. The common trace $f$ gives agreement on each overlapping inward piece by local uniqueness. The extensions therefore glue on a relative neighborhood of $\partial D$ in $\overline D$ whose complement is compact and contained in $D$. This is the local-uniqueness step in the proof of Corollary 3.4.2.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §3.4, Theorem 3.4.1(i), p. 126, and proof of Corollary 3.4.2, p. 128, up to the existence of the compact interior set.
