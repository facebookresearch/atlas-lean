/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Adjunction.ComonadChoice
public import MathlibExt.CategoryTheory.Comonad.BarResolutionMap
public import MathlibExt.CategoryTheory.Comonad.PowerMap

/-!
# Bar comparison for independently supplied adjunctions

The actual induced comonad iso is sent through the existing power and augmented-bar
functors. The point map is the identity, and all face, degeneracy and coefficient squares
come from those actual functor maps. Composition compares independently supplied
adjunction structures through the canonical right-adjoint comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe uC vC uD vD uJ vJ

namespace CategoryTheory.Adjunction.ComonadChoice

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {L₀ L₁ : D ⥤ C} {R₀ R₁ : C ⥤ D}
  (a : L₀ ⊣ R₀) (b : L₁ ⊣ R₁) (r : R₀ ≅ R₁)

/-- Each actual power functor receives the canonical independent-adjunction comparison. -/
def powerIso (n : ℕ) : Comonad.comonadPow a.toComonad n ≅ Comonad.comonadPow b.toComonad n :=
  Comonad.powerIso (iso a b r) n

/-- The actual degree-one power comparison is the actual comonad component. -/
@[simp]
theorem powerIso_one_hom_app (M : C) : (powerIso a b r 1).hom.app M =
    L₀.map (r.hom.app M) ≫ (RightIsoComparison.comparison a b r).hom.app (R₁.obj M) :=
  (Comonad.powerMap_one_app (iso a b r).hom M).trans (iso_hom_app a b r M)

/-- The canonical actual isomorphism of the two independently supplied augmented bars. -/
def barIso (M : C) : Comonad.resolutionAugmented a.toComonad M ≅
    Comonad.resolutionAugmented b.toComonad M :=
  Comonad.resolutionIso (iso a b r) M

/-- Every forward bar component is the corresponding actual comonad power map. -/
@[simp]
theorem barIso_hom_left_app (M : C) (n : ℕ) :
    (barIso a b r M).hom.left.app (op ⦋n⦌) =
      (Comonad.powerMap (iso a b r).hom (n + 1)).app M :=
  Comonad.resolutionChange_left_app _ _ _

/-- Every inverse bar component is the corresponding actual inverse power map. -/
@[simp]
theorem barIso_inv_left_app (M : C) (n : ℕ) :
    (barIso a b r M).inv.left.app (op ⦋n⦌) =
      (Comonad.powerMap (iso a b r).inv (n + 1)).app M :=
  Comonad.resolutionChange_left_app _ _ _

/-- The augmented forward point map is the actual identity on the original coefficient object. -/
@[simp]
theorem barIso_hom_right (M : C) : (barIso a b r M).hom.right = 𝟙 M :=
  Comonad.resolutionChange_right _ _

/-- The inverse point map is the same actual identity. -/
@[simp]
theorem barIso_inv_right (M : C) : (barIso a b r M).inv.right = 𝟙 M :=
  Comonad.resolutionChange_right _ _

/-- The bar comparison commutes with the actual two augmentations. -/
@[reassoc]
theorem barIso_augmentation (M : C) :
    (barIso a b r M).hom.left ≫ (Comonad.resolutionAugmented b.toComonad M).hom =
      (Comonad.resolutionAugmented a.toComonad M).hom ≫ (SimplicialObject.const C).map (𝟙 M) :=
  Comonad.resolutionChange_augmentation _ _

/-- An actual coefficient map commutes with the entire augmented comparison. -/
@[reassoc]
theorem barIso_naturality {M N : C} (f : M ⟶ N) :
    (barIso a b r M).hom ≫ Comonad.resolutionHom b.toComonad f =
      Comonad.resolutionHom a.toComonad f ≫ (barIso a b r N).hom :=
  Comonad.resolutionChange_naturality _ f

/-- The canonical bar comparison retains each native face square. -/
@[reassoc]
theorem barIso_face (M : C) (n : ℕ) (i : Fin (n + 2)) :
    (barIso a b r M).hom.left.app (op ⦋n + 1⦌) ≫
        (Comonad.resolutionBar b.toComonad M).δ i =
      (Comonad.resolutionBar a.toComonad M).δ i ≫
        (barIso a b r M).hom.left.app (op ⦋n⦌) :=
  ((barIso a b r M).hom.left.naturality (SimplexCategory.δ i).op).symm

/-- It retains each native degeneracy square as well. -/
@[reassoc]
theorem barIso_degeneracy (M : C) (n : ℕ) (i : Fin (n + 1)) :
    (barIso a b r M).hom.left.app (op ⦋n⦌) ≫
        (Comonad.resolutionBar b.toComonad M).σ i =
      (Comonad.resolutionBar a.toComonad M).σ i ≫
        (barIso a b r M).hom.left.app (op ⦋n + 1⦌) :=
  ((barIso a b r M).hom.left.naturality (SimplexCategory.σ i).op).symm

/-- In degree zero, the actual bar map is the mapped right iso and canonical left component. -/
theorem barIso_hom_zero (M : C) :
    (barIso a b r M).hom.left.app (op ⦋0⦌) = L₀.map (r.hom.app M) ≫
      (RightIsoComparison.comparison a b r).hom.app (R₁.obj M) :=
  (barIso_hom_left_app a b r M 0).trans
    ((Comonad.powerMap_one_app (iso a b r).hom M).trans (iso_hom_app a b r M))

/-- A supplied left-adjoint iso gives the actual canonical independent-target bar iso. -/
def barIsoOfLeft (e : L₀ ≅ L₁) (M : C) : Comonad.resolutionAugmented a.toComonad M ≅
    Comonad.resolutionAugmented b.toComonad M :=
  Comonad.resolutionIso (isoOfLeft a b e) M

/-- Its degree-zero map keeps the supplied left component and the native right mate. -/
theorem barIsoOfLeft_hom_zero (e : L₀ ≅ L₁) (M : C) :
    (barIsoOfLeft a b e M).hom.left.app (op ⦋0⦌) =
      L₀.map ((rightIsoOfLeft a b e).hom.app M) ≫ e.hom.app (R₁.obj M) :=
  (Comonad.resolutionChange_left_app (isoOfLeft a b e).hom M 0).trans
    ((Comonad.powerMap_one_app (isoOfLeft a b e).hom M).trans (isoOfLeft_hom_app a b e M))

/-- The actual independent-target bar augmentation is retained for a supplied left iso. -/
@[reassoc]
theorem barIsoOfLeft_augmentation (e : L₀ ≅ L₁) (M : C) :
    (barIsoOfLeft a b e M).hom.left ≫ (Comonad.resolutionAugmented b.toComonad M).hom =
      (Comonad.resolutionAugmented a.toComonad M).hom ≫ (SimplicialObject.const C).map (𝟙 M) :=
  Comonad.resolutionChange_augmentation _ _

/-- Left-iso independent-adjunction bar comparison commutes with every actual coefficient map. -/
@[reassoc]
theorem barIsoOfLeft_naturality (e : L₀ ≅ L₁) {M N : C} (f : M ⟶ N) :
    (barIsoOfLeft a b e M).hom ≫ Comonad.resolutionHom b.toComonad f =
      Comonad.resolutionHom a.toComonad f ≫ (barIsoOfLeft a b e N).hom :=
  Comonad.resolutionChange_naturality _ f

/-- Actual common-left adjunction choices compare their bars using native right uniqueness. -/
def barIsoOfCommonLeft {L : D ⥤ C} (a : L ⊣ R₀) (b : L ⊣ R₁) (M : C) :
    Comonad.resolutionAugmented a.toComonad M ≅
      Comonad.resolutionAugmented b.toComonad M :=
  Comonad.resolutionIso (isoOfCommonLeft a b) M

/-- The common-left bar degree-zero map is the actual mapped native right comparison. -/
theorem barIsoOfCommonLeft_hom_zero {L : D ⥤ C} (a : L ⊣ R₀) (b : L ⊣ R₁) (M : C) :
    (barIsoOfCommonLeft a b M).hom.left.app (op ⦋0⦌) =
      L.map ((a.rightAdjointUniq b).hom.app M) :=
  (Comonad.resolutionChange_left_app (isoOfCommonLeft a b).hom M 0).trans
    ((Comonad.powerMap_one_app (isoOfCommonLeft a b).hom M).trans
      (isoOfCommonLeft_hom_app a b M))

/-- The common-left comparison preserves the actual augmented coefficient point. -/
@[simp]
theorem barIsoOfCommonLeft_hom_right {L : D ⥤ C} (a : L ⊣ R₀) (b : L ⊣ R₁) (M : C) :
    (barIsoOfCommonLeft a b M).hom.right = 𝟙 M := Comonad.resolutionChange_right _ _

/-- The actual bar isomorphisms assemble over all coefficient objects. -/
def barNatIso : Comonad.resolutionAugmentedFunctor a.toComonad ≅
    Comonad.resolutionAugmentedFunctor b.toComonad :=
  (Comonad.resolutionComonadFunctor (C := C)).mapIso (iso a b r)

/-- Each coefficient component is the actual canonical augmented bar comparison. -/
@[simp]
theorem barNatIso_app (M : C) : (barNatIso a b r).app M = barIso a b r M := rfl

/-- Any coefficient diagram inherits the actual canonical bar comparison. -/
def barDiagramIso {J : Type uJ} [Category.{vJ} J] (M : J ⥤ C) :
    M ⋙ Comonad.resolutionAugmentedFunctor a.toComonad ≅
      M ⋙ Comonad.resolutionAugmentedFunctor b.toComonad :=
  Functor.isoWhiskerLeft M (barNatIso a b r)

/-- The diagram component is the unchanged actual comparison at the given coefficient object. -/
@[simp]
theorem barDiagramIso_app {J : Type uJ} [Category.{vJ} J] (M : J ⥤ C) (j : J) :
    (barDiagramIso a b r M).app j = barIso a b r (M.obj j) := rfl

/-- Identity comparison retains the actual identity augmented bar. -/
@[simp]
theorem barIso_refl (M : C) : barIso a a (Iso.refl R₀) M = Iso.refl _ := by
  rw [barIso, iso_refl, Comonad.resolutionIso_refl]

section Composition

variable {L₂ : D ⥤ C} {R₂ : C ⥤ D} (d : L₂ ⊣ R₂) (s : R₁ ≅ R₂)

/-- Independently supplied adjunction comparisons compose on the actual augmented bars. -/
theorem barIso_comp (M : C) :
    barIso a b r M ≪≫ barIso b d s M = barIso a d (r ≪≫ s) M := by
  exact (Comonad.resolutionIso_trans (iso a b r) (iso b d s) M).symm.trans
    (congrArg (fun e => Comonad.resolutionIso e M) (iso_comp a b d r s))

/-- The coefficient-wise bar natural isomorphisms retain the same comparison composition. -/
theorem barNatIso_comp : barNatIso a b r ≪≫ barNatIso b d s = barNatIso a d (r ≪≫ s) := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  exact congrArg Iso.hom (barIso_comp a b r d s M)

/-- Actual independently supplied left-adjoint bar comparisons retain composition. -/
theorem barIsoOfLeft_comp (e : L₀ ≅ L₁) (e' : L₁ ≅ L₂) (M : C) :
    barIsoOfLeft a b e M ≪≫ barIsoOfLeft b d e' M = barIsoOfLeft a d (e ≪≫ e') M :=
  (Comonad.resolutionIso_trans (isoOfLeft a b e) (isoOfLeft b d e') M).symm.trans
    (congrArg (fun c => Comonad.resolutionIso c M) (isoOfLeft_comp a b d e e'))

end Composition

end CategoryTheory.Adjunction.ComonadChoice

end
