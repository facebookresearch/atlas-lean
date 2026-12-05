# Moreau–Rockafellar sum rule

For proper convex f,g on a real normed X, ∂f(x)+∂g(x)⊂∂(f+g)(x). If g is norm-continuous at some common finite point, equality holds for every x. In finite-dimensional X a nonempty intersection of the relative domain interiors also suffices. Without qualification the original tangent disk and lower half-plane give strict inclusion.

## Proof sketch

The unconditional inclusion follows by adding subgradient inequalities. For equality normalize at a subgradient of the sum, separate the strict epigraph difference from0, and use the domain neighborhood to prove that the real height coefficient is positive. This splits the subgradient. In finite dimension apply the same argument in the span of the domain difference; common relative interior supplies its required neighborhood. The separately computed normal cones prove the strict-inclusion example.

## Depends on

- [Subdifferential of a convex function](convex-subdifferential.md)
- [Proper lower semicontinuous convex functions](sum-rules-and-qualification/convex-functions-and-normal-cones/proper-closed-convex-function.md)

## Proof depends on

- [The unconditional subgradient sum inclusion](sum-rules-and-qualification/subgradient-sum-inclusion.md)
- [The subgradient sum rule with a norm-continuity qualification](sum-rules-and-qualification/qualified-normed-subgradient-sum.md)
- [The subgradient sum rule under a finite-dimensional relative-interior qualification](sum-rules-and-qualification/finite-relative-interior-subgradient-sum.md)
- [The subgradient sum inclusion can be strict without qualification](sum-rules-and-qualification/qualification-counterexample/unqualified-subgradient-sum-strict.md)

## Sources

- Mathlib, fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean), geometric_hahn_banach_open and geometric_hahn_banach_open_point, full proofs, lines89–130.
- Atlas-Lean, public revision a4027e7c17e55751cd10e36adfbe23c97a773398, existing convex-subdifferential implementation — [source edition](https://github.com/facebookresearch/atlas-lean/blob/a4027e7c17e55751cd10e36adfbe23c97a773398/MathlibExt/Analysis/Convex/Subdifferential.lean), MetaMathlibExt.convexSubdifferential and mem_convexSubdifferential_iff, complete definitions; finite-value guards are explicit.
- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming 170 (2018), 177–206, DOI 10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), §1 equations(1.10)–(1.14), Theorem1.4, printed pp.179–180; §2 proper/closed convex and indicator notation, pp.181–182.
- E. K. Ryu and S. Boyd, A Primer on Monotone Operator Methods, Applied and Computational Mathematics 15(1) (2016), 3–43 — [source edition](https://web.stanford.edu/~boyd/papers/pdf/monotone_primer.pdf), §2, subdifferential and proper/closed definitions, printed pp.4–5; normal-cone operator and indicator comparison, printed p.12.

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 23 (subgradients) and Theorem 23.8 (sum rule)
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Chapter 16
