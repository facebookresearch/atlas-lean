# The subdifferential vanishes outside the finite domain

For the subdifferential convention requiring a finite function value, ∂f(x)=empty if f(x)=+infinity or -infinity. Consequently, for f,g never -infinity, both ∂(f+g)(x) and ∂f(x)+∂g(x) are empty whenever at least one of f(x),g(x) is +infinity.

## Proof sketch

The canonical native membership formula explicitly requires f(x) to differ from both infinities. At an infinite point no member can satisfy that guard. With neither function taking -infinity, their sum is +infinity as soon as one value is +infinity; at least one Minkowski summand is empty as well.

## Depends on

- [Subdifferential of a convex function](../convex-subdifferential.md)

## Proof depends on

- [Membership in the convex subdifferential](../mem-convex-subdifferential-iff.md)

## Sources

- Atlas-Lean, public revision a4027e7c17e55751cd10e36adfbe23c97a773398, existing convex-subdifferential implementation — [source edition](https://github.com/facebookresearch/atlas-lean/blob/a4027e7c17e55751cd10e36adfbe23c97a773398/MathlibExt/Analysis/Convex/Subdifferential.lean), MetaMathlibExt.convexSubdifferential and mem_convexSubdifferential_iff, complete definitions; finite-value guards are explicit.
