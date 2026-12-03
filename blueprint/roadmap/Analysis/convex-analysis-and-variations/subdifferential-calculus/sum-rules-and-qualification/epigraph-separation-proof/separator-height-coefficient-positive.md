# The epigraph separator has positive height coefficient

Suppose C=C(F,G) has a projection containing a neighborhood of0 in X. If a nonzero continuous linear functional Φ(x,r)=p(x)+βr is nonnegative on C, then β>0.

## Proof sketch

Upward closure of C forces β≥0. If β=0, nonnegativity says p≥0 on a neighborhood of0; evaluating both small x and -x forces p=0. Then Φ=0, a contradiction. Thus β is positive.

## Depends on

- [The strict epigraph-difference set](normalized-strict-epigraph-difference.md)
- [Continuous dual of a topological module](../../../../../Topology/topological-modules/dual-space.md)

## Sources

- Mathlib, fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean), geometric_hahn_banach_open and geometric_hahn_banach_open_point, full proofs, lines89–130.
- Atlas-Lean, public revision a4027e7c17e55751cd10e36adfbe23c97a773398, existing convex-subdifferential implementation — [source edition](https://github.com/facebookresearch/atlas-lean/blob/a4027e7c17e55751cd10e36adfbe23c97a773398/MathlibExt/Analysis/Convex/Subdifferential.lean), MetaMathlibExt.convexSubdifferential and mem_convexSubdifferential_iff, complete definitions; finite-value guards are explicit.
