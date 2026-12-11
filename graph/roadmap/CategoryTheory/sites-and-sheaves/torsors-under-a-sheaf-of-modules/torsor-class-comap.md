# The class of a pulled-back torsor

Let `F : D ⥤ C` be a continuous and cocontinuous
functor of sites such that precomposition with `F`, from sheaves of `R`-modules on `C` to sheaves
on `D`, is exact. For an `M`-torsor `P` on `C`, the class of `P ∘ F` (`comap`) in
`Ext¹(R_D, M ∘ F)` is the image of the class of `P` under the map
`Ext¹(R_C, M) → Ext¹(R_C ∘ F, M ∘ F)` induced by precomposition with `F`, composed with the
canonical map `R_D ⟶ R_C ∘ F` (`toPushforwardConstantSheaf`).
