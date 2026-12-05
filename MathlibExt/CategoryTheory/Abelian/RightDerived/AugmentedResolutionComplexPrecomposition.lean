/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import MathlibExt.CategoryTheory.Abelian.RightDerived.AugmentedResolutionPrecomposition
public import MathlibExt.CategoryTheory.Abelian.RightDerived.AugmentedResolutionIso
public import Mathlib.Algebra.Homology.Additive

/-!
# Augmented cohomology comparison after complex precomposition

For abelian `C,D,A`, an additive injective- and homology-preserving
`J : C → D`, additive `P : C → A`, `B : D → A`, and `P ≅ J ⋙ B`,
an isomorphism between `J(I)` and a coaugmented complex `K` gives a
comparison square from `Hⁿ(P(I))` to `R^nB(J(X))`. Preserving the
coaugmentation proves this square commutes.
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u₁ u₂ u₃ v₁ v₂ v₃
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasInjectiveResolutions D]
  {A : Type u₃} [Category.{v₃} A] [Abelian A]
variable (J : C ⥤ D) [J.Additive] [J.PreservesInjectiveObjects] [J.PreservesHomology]
  (B : D ⥤ A) [B.Additive] {P : C ⥤ A} [P.Additive]

/-- If the isomorphism from `J(I)` to `K` carries the mapped coaugmentation to
`κ`, the native complex-precomposition transport followed by the comparison
for `K` equals comparison for `I` followed by right-derived precomposition. -/
theorem augmentedComplexPrecomposition_of_augmentation (α : P ≅ J ⋙ B) {X : C}
    (I : CochainComplex C ℕ) (ι : (CochainComplex.single₀ C).obj X ⟶ I) [QuasiIso ι]
    (K : CochainComplex D ℕ) (κ : (CochainComplex.single₀ D).obj (J.obj X) ⟶ K)
    [QuasiIso κ] (e : (J.mapHomologicalComplex (ComplexShape.up ℕ)).obj I ≅ K)
    (h : ((HomologicalComplex.singleMapHomologicalComplex J (ComplexShape.up ℕ) 0).inv.app X ≫
        (J.mapHomologicalComplex (ComplexShape.up ℕ)).map ι) ≫ e.hom = κ) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((((Functor.mapHomologicalComplexCompIso α.symm (ComplexShape.up ℕ)).app I).symm ≪≫
          (B.mapHomologicalComplex (ComplexShape.up ℕ)).mapIso e).hom) n ≫
        B.augmentedResolutionToRightDerivedHom K κ n =
      P.augmentedResolutionToRightDerivedHom I ι n ≫
        (rightDerivedPrecompIsoOfIso J B α n).hom.app X := by
  let ρ := (HomologicalComplex.singleMapHomologicalComplex J (ComplexShape.up ℕ) 0).inv.app X ≫
    (J.mapHomologicalComplex (ComplexShape.up ℕ)).map ι
  have hi := B.augmentedResolutionToRightDerivedHom_iso ρ κ e h n
  have hp := J.augmentedResolutionToRightDerivedHom_precomposition B α I ι n
  let H := HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) n
  let a := (NatTrans.mapHomologicalComplex α.hom (ComplexShape.up ℕ)).app I
  let b := (Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ B))
    (ComplexShape.up ℕ)).inv.app I
  let c := (B.mapHomologicalComplex (ComplexShape.up ℕ)).map e.hom
  let χ := ((Functor.mapHomologicalComplexCompIso α.symm (ComplexShape.up ℕ)).app I).symm
  have hχ : χ.hom = a ≫ b := by
    apply HomologicalComplex.hom_ext
    intro i
    change α.hom.app (I.X i) = α.hom.app (I.X i) ≫ 𝟙 _
    exact (Category.comp_id _).symm
  let d : H.obj ((B.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) ⟶
      (B.rightDerived n).obj (J.obj X) := B.augmentedResolutionToRightDerivedHom K κ n
  let s : H.obj ((B.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((J.mapHomologicalComplex (ComplexShape.up ℕ)).obj I)) ⟶
      (B.rightDerived n).obj (J.obj X) := B.augmentedResolutionToRightDerivedHom
    ((J.mapHomologicalComplex (ComplexShape.up ℕ)).obj I) ρ n
  change H.map c ≫ d = s at hi
  change P.augmentedResolutionToRightDerivedHom I ι n ≫
    (rightDerivedPrecompIsoOfIso J B α n).hom.app X = H.map a ≫ H.map b ≫ s at hp
  change H.map (χ.hom ≫ c) ≫ d = _
  rw [hχ, H.map_comp, H.map_comp]
  simp only [Category.assoc]
  rw [hi]
  exact hp.symm

end CategoryTheory.Functor
