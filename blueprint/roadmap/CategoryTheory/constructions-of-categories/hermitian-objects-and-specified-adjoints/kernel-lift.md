# Kernel Lift

In a category `C` with zero morphisms, let `D : Cᵒᵖ ⥤ C` preserve them and let
`δ : 𝟭 C ⟶ D.rightOp ⋙ D` be natural. For Hermitian objects `K`, `X`, `Y`, `Z`,
given `k : K ⟶ X`, `f : X ⟶ Y`, `w : k ≫ f = 0`, a limiting ambient kernel fork
`hi` of `f.hom` with leg `k.hom` and a colimiting ambient cokernel cofork `hr` of
`f.adjoint` with leg `k.adjoint`, each `g : Z ⟶ X` with `wg : g ≫ f = 0` determines a pair
`Z ⟶ K`.
Its forward map is `hi.lift (KernelFork.ofι g.hom _)`; its adjoint is
`hr.desc (CokernelCofork.ofπ g.adjoint _)`, and the pair satisfies the Hermitian relation.
