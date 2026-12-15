# Of Group Operations

In a braided Cartesian category with internal ring `R`, the module on `P.X` with
addition `P.grp.mul`, zero `P.grp.one`, negation `P.grp.inv`, and scalar arrow `s : R ⊗ P.X ⟶ P.X`,
constructed from `P : Grp C`, an `R`-module `M`, an isomorphism `e : P.X ≅ M.X`, and the equations
`P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X]` and
`s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]`.
