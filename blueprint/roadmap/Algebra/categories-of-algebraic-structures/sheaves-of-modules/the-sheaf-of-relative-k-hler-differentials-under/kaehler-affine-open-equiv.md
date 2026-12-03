# Sections of `Ω_{X/R}` over an affine open (Stacks Project, Tag 01UT)

For a scheme `X`
over a ring `R` (via `f : X ⟶ Spec R`) and an affine open `U ⊆ X`, the `Γ(X, U)`-module
`Γ(Ω_{X/R}, U)` is isomorphic to the module of Kähler differentials `Ω[Γ(X, U)⁄R]`, where `R` acts
on `Γ(X, U)` through `f.constToPresheaf.app (op U)`. By `kaehlerAffineOpenEquiv_d` the
isomorphism sends the universal derivation `d s` of `s ∈ Γ(X, U)` to `d s`. It is obtained from
`kaehlerRestrictIso` for `hU.fromSpec : Spec Γ(X, U) ⟶ X` and the affine computation
`kaehlerSpecΓIso`. The base is the constant ring `R` rather than an affine open of a base scheme
`S`.
