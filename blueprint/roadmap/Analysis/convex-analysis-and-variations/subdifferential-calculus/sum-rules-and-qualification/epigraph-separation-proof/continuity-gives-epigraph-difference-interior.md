# Continuity gives interior to the strict epigraph difference

If F,G are as above and G is norm-continuous at some z∈dom F∩dom G, then C(F,G) has nonempty interior in X×R, and its projection contains a norm neighborhood of0.

## Proof sketch

For v close to z, G(v) is finite and bounded above by M. Put u=z and v=z-w. For all sufficiently small w and all r>F(z)+M, (w,r) lies in C. This includes a product of a ball around0 and a nonempty open height interval, proving both assertions.

## Depends on

- [The strict epigraph-difference set](normalized-strict-epigraph-difference.md)

## Sources

- Mathlib, fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean), geometric_hahn_banach_open and geometric_hahn_banach_open_point, full proofs, lines89–130.
- Atlas-Lean, public revision a4027e7c17e55751cd10e36adfbe23c97a773398, existing convex-subdifferential implementation — [source edition](https://github.com/facebookresearch/atlas-lean/blob/a4027e7c17e55751cd10e36adfbe23c97a773398/MathlibExt/Analysis/Convex/Subdifferential.lean), MetaMathlibExt.convexSubdifferential and mem_convexSubdifferential_iff, complete definitions; finite-value guards are explicit.
