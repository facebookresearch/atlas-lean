# Cokernel Desc

In a category `C` with zero morphisms, let `D : Cᵒᵖ ⥤ C` preserve them and let
`δ : 𝟭 C ⟶ D.rightOp ⋙ D` be natural. For Hermitian objects `X`, `Y`, `Q`, `Z`,
given `f : X ⟶ Y`, `p : Y ⟶ Q`, `wp : f ≫ p = 0`, a colimiting ambient cokernel
cofork `hp` of `f.hom` with leg `p.hom` and a limiting ambient kernel fork `hj` of
`f.adjoint` with leg `p.adjoint`, each `g : Y ⟶ Z` with `wg : f ≫ g = 0` determines a pair
`Q ⟶ Z`.
Its forward map is `hp.desc (CokernelCofork.ofπ g.hom _)`; its adjoint is
`hj.lift (KernelFork.ofι g.adjoint _)`, and the pair satisfies the Hermitian relation.
