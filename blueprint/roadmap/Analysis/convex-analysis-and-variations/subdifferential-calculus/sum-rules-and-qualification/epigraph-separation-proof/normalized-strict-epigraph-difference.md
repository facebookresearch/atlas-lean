# The strict epigraph-difference set

For proper convex F,G:X→$(-infinity,+infinity]$, finite at0, let C(F,G)={(u-v,r):u∈dom F,v∈dom G,r>F(u)+G(v)}⊂X×R. It is convex, is upward closed in its real coordinate, and its projection is dom F-dom G.

## Construction

Convexity follows from the convex function inequalities and the strict upper inequality. Adding a positive real height keeps membership. Every domain difference has some height above the finite sum, giving the exact projection.

## Depends on

- [Proper lower semicontinuous convex functions](../convex-functions-and-normal-cones/proper-closed-convex-function.md)

## Sources

- Mathlib, fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean), geometric_hahn_banach_open and geometric_hahn_banach_open_point, full proofs, lines89–130.
- Atlas-Lean, public revision a4027e7c17e55751cd10e36adfbe23c97a773398, existing convex-subdifferential implementation — [source edition](https://github.com/facebookresearch/atlas-lean/blob/a4027e7c17e55751cd10e36adfbe23c97a773398/MathlibExt/Analysis/Convex/Subdifferential.lean), MetaMathlibExt.convexSubdifferential and mem_convexSubdifferential_iff, complete definitions; finite-value guards are explicit.
