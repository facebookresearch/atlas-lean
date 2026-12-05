# Map Right

Right-linear balanced map induced by compatible factor maps.

Ground-linear factor maps `f` and `g` preserving the balancing actions, with `g` also
preserving the right `S`-action, induce an `Sᵐᵒᵖ`-linear map between the balanced quotients
equipped with `rightModule`.

## Context

Here `k` is a commutative ring, `R,S` are semirings, and `Q,N` are additive commutative groups
with ground `k`-modules, a right `R`-action on `Q` and a left `R`-action on `N`.

The pure class `q⊠n` lies in the quotient of `Q⊗_kN` by `(q·r)⊗n=q⊗(r•n)`; the outer `Sᵐᵒᵖ`-action
on `N` commutes with its `k`- and left `R`-actions.

For the source and target factors, the required equations are `f(q·r)=f(q)·r`, `g(r•n)=r•g(n)` and
`g(t•n)=t•g(n)` for `t∈Sᵐᵒᵖ`.

Its pure-class value is `mapRight f g (q⊠n)=f(q)⊠g(n)` for the indicated right-module structures.
