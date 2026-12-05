# Map right Action

Balanced factor map intertwines right outer operators.

Let `f : Q →ₗ[k] Q'` preserve the right `R`-action and `g : N →ₗ[k] N'` preserve the left
`R`-action and the right `S`-action. The induced balanced map composed after a source right
operator equals the corresponding target right operator composed after the balanced map.

## Context

Here `k` is a commutative ring, `R,S` are semirings, and `Q,N` are additive commutative groups
with ground `k`-modules, a right `R`-action on `Q` and a left `R`-action on `N`.

The pure class `q⊠n` lies in the quotient of `Q⊗_kN` by `(q·r)⊗n=q⊗(r•n)`; the outer `Sᵐᵒᵖ`-action
on `N` commutes with its `k`- and left `R`-actions.

For the source and target factors, the required equations are `f(q·r)=f(q)·r`, `g(r•n)=r•g(n)` and
`g(t•n)=t•g(n)` for `t∈Sᵐᵒᵖ`.

With `F(q⊠n)=f(q)⊠g(n)` and `ρ_t(q⊠n)=q⊠(t•n)`, the intertwining formula is `F∘ρ_t=ρ′_t∘F`.
