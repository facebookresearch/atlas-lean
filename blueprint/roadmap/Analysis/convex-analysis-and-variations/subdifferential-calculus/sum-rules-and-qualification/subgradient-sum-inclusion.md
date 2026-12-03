# The unconditional subgradient sum inclusion

For proper convex f,g on real normed X and x∈dom f∩dom g, ∂f(x)+∂g(x)⊂∂(f+g)(x).

## Proof sketch

Add the two defining affine lower-bound inequalities. Their sum has slope p+q and passes through (x,f(x)+g(x)), proving membership in the subdifferential of the sum.

## Depends on

- [Subdifferential of a convex function](../convex-subdifferential.md)
- [Proper lower semicontinuous convex functions](convex-functions-and-normal-cones/proper-closed-convex-function.md)

## Proof depends on

- [Membership in the convex subdifferential](../mem-convex-subdifferential-iff.md)

## Sources

- Atlas-Lean, public revision a4027e7c17e55751cd10e36adfbe23c97a773398, existing convex-subdifferential implementation — [source edition](https://github.com/facebookresearch/atlas-lean/blob/a4027e7c17e55751cd10e36adfbe23c97a773398/MathlibExt/Analysis/Convex/Subdifferential.lean), MetaMathlibExt.convexSubdifferential and mem_convexSubdifferential_iff, complete definitions; finite-value guards are explicit.
