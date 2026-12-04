# The subgradient sum rule under a finite-dimensional relative-interior qualification

For proper convex f,g on a finite-dimensional real normed X, if ri(dom f)∩ri(dom g) is nonempty, then ∂(f+g)(x)=∂f(x)+∂g(x) for all x. In particular this gives the original R^n variant.

## Proof sketch

Normalize F,G at a common finite x exactly as in the norm-continuity proof. Work in M=span(dom F-dom G). The common-relative-interior lemma gives interior and a projection neighborhood in M×R. Separation there and positivity of β produce the subgradient splitting on M. Both domains lie in M because each contains0. Extend p from M to X by extending a basis; finite-dimensional linear functionals are continuous. The same two affine lower-bound inequalities hold for all finite-domain points in X, and are automatic elsewhere. The unconditional inclusion and empty-domain guards finish the proof.

## Depends on

- [Subdifferential of a convex function](../convex-subdifferential.md)
- [Proper lower semicontinuous convex functions](convex-functions-and-normal-cones/proper-closed-convex-function.md)
- [Relative interior in the affine hull](../../relative-interiors/relative-interior.md)

## Proof depends on

- [The unconditional subgradient sum inclusion](subgradient-sum-inclusion.md)
- [Common relative interior gives relative interior to the epigraph difference](epigraph-separation-proof/relative-interior-gives-epigraph-difference-interior.md)
- [A convex boundary admits a nonzero supporting functional](epigraph-separation-proof/convex-boundary-support-functional.md)
- [The epigraph separator has positive height coefficient](epigraph-separation-proof/separator-height-coefficient-positive.md)
- [The subdifferential vanishes outside the finite domain](subdifferential-empty-outside-domain.md)

## Sources

- Mathlib, fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean), geometric_hahn_banach_open and geometric_hahn_banach_open_point, full proofs, lines89–130.
- Atlas-Lean, public revision a4027e7c17e55751cd10e36adfbe23c97a773398, existing convex-subdifferential implementation — [source edition](https://github.com/facebookresearch/atlas-lean/blob/a4027e7c17e55751cd10e36adfbe23c97a773398/MathlibExt/Analysis/Convex/Subdifferential.lean), MetaMathlibExt.convexSubdifferential and mem_convexSubdifferential_iff, complete definitions; finite-value guards are explicit.
- E. K. Ryu and S. Boyd, A Primer on Monotone Operator Methods, Applied and Computational Mathematics 15(1) (2016), 3–43 — [source edition](https://web.stanford.edu/~boyd/papers/pdf/monotone_primer.pdf), §2, subdifferential and proper/closed definitions, printed pp.4–5; normal-cone operator and indicator comparison, printed p.12.
