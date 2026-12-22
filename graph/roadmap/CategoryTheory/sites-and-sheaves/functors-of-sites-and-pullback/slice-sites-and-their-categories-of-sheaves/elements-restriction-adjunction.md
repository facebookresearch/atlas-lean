# Elements Restriction Adjunction

For a sheaf `A : Sheaf J (Type w)`, the adjunction whose right adjoint is the restriction
`(Functor.Elements.π A.obj).leftOp.sheafPushforwardContinuous (Type w) (J.elements A.obj) J`,
`S ↦ ((X, a) ↦ S.obj.obj X)`, and whose left adjoint
`(overEquivElements A).inverse ⋙ Over.forget A` sends a sheaf `F` on the site of elements to its
total sheaf `X ↦ Σ a : A.obj.obj X, F.obj.obj (op (op (X, a)))`. A morphism `φ` from the total
sheaf of `F` to `S` corresponds to the morphism of sheaves on the site of elements whose
component at `(X, a)` is `s ↦ φ.hom.app X ⟨a, s⟩`; conversely `ψ` corresponds to
`⟨a, s⟩ ↦ ψ.hom.app (X, a) s`.
