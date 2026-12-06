# Cokernel Cofork Is Colimit

For `C` with zero morphisms, zero-preserving `D` and natural `δ`, let `f : X ⟶ Y`
and `p : Y ⟶ Q` be adjointable pairs with `wp : f ≫ p = 0`.
If `p.hom` is a colimiting cokernel of `f.hom` and `p.adjoint` a limiting kernel
of `f.adjoint`, then `CokernelCofork.ofπ p wp` is a colimiting cofork in the Hermitian category.
