# Common relative interior gives relative interior to the epigraph difference

Let X be finite-dimensional real normed, F,G proper convex and finite at0, with z∈ri(dom F)∩ri(dom G). Set M=span(dom F-dom G). Then C(F,G) has nonempty interior in M×R, and its projection contains a neighborhood of0 in M.

## Proof sketch

Since0 belongs to both domains, their affine hulls are linear subspaces L1,L2 and M=L1+L2. The preceding local-upper-bound lemma bounds F and G on relative neighborhoods of z. The surjective finite-dimensional linear map (l1,l2)↦l1-l2 onto M has a bounded linear right inverse, obtained by choosing and lifting a basis. Therefore every small w has small l1,l2 with w=l1-l2. Set u=z+l1,v=z+l2. Their function values have a common finite upper bound, so C contains a product ball in M and an open height interval. The projection assertion follows as well.

## Depends on

- [The strict epigraph-difference set](normalized-strict-epigraph-difference.md)
- [Relative interior in the affine hull](../../../relative-interiors/relative-interior.md)

## Proof depends on

- [A convex function is locally bounded above in its domain relative interior](relative-interior-convex-local-upper-bound.md)

## Sources

- Mathlib, fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean), geometric_hahn_banach_open and geometric_hahn_banach_open_point, full proofs, lines89–130.
- E. K. Ryu and S. Boyd, A Primer on Monotone Operator Methods, Applied and Computational Mathematics 15(1) (2016), 3–43 — [source edition](https://web.stanford.edu/~boyd/papers/pdf/monotone_primer.pdf), §2, subdifferential and proper/closed definitions, printed pp.4–5; normal-cone operator and indicator comparison, printed p.12.
