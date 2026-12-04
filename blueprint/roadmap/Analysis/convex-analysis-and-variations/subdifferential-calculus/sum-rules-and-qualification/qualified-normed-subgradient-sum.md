# The subgradient sum rule with a norm-continuity qualification

Let f,g be proper convex functions on a real normed X. If g is norm-continuous at some z∈dom f∩dom g, then ∂(f+g)(x)=∂f(x)+∂g(x) for every x∈X.

## Proof sketch

Only the reverse inclusion needs proof at a common finite x. For ℓ∈∂(f+g)(x), put F(y)=f(x+y)-f(x)-ℓ(y), G(y)=g(x+y)-g(x). They are proper convex and F(0)=G(0)=0, with F+G≥0. Thus0∉C(F,G) and (0,ε)∈C for ε>0, so0 is in its closure. Continuity gives nonempty interior and a projection neighborhood. Separate by Φ(y,r)=p(y)+βr with β>0. Set v=0 and then u=0, and let the strict height decrease to its finite lower endpoint. These inequalities give F(y)≥-p(y)/β and G(y)≥p(y)/β. Therefore ℓ-p/β∈∂f(x), p/β∈∂g(x), and their sum is ℓ. Outside the common domain both sides are empty by the native finite-value guards.

## Depends on

- [Subdifferential of a convex function](../convex-subdifferential.md)
- [Proper lower semicontinuous convex functions](convex-functions-and-normal-cones/proper-closed-convex-function.md)

## Proof depends on

- [The unconditional subgradient sum inclusion](subgradient-sum-inclusion.md)
- [Continuity gives interior to the strict epigraph difference](epigraph-separation-proof/continuity-gives-epigraph-difference-interior.md)
- [A convex boundary admits a nonzero supporting functional](epigraph-separation-proof/convex-boundary-support-functional.md)
- [The epigraph separator has positive height coefficient](epigraph-separation-proof/separator-height-coefficient-positive.md)
- [The subdifferential vanishes outside the finite domain](subdifferential-empty-outside-domain.md)

## Sources

- Mathlib, fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean), geometric_hahn_banach_open and geometric_hahn_banach_open_point, full proofs, lines89–130.
- Atlas-Lean, public revision a4027e7c17e55751cd10e36adfbe23c97a773398, existing convex-subdifferential implementation — [source edition](https://github.com/facebookresearch/atlas-lean/blob/a4027e7c17e55751cd10e36adfbe23c97a773398/MathlibExt/Analysis/Convex/Subdifferential.lean), MetaMathlibExt.convexSubdifferential and mem_convexSubdifferential_iff, complete definitions; finite-value guards are explicit.
