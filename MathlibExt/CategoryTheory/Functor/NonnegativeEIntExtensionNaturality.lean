/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.NonnegativeEIntExtension

/-!
# Morphisms of completed nonnegative cocones

The original zero extension of a natural diagram is functorial in a natural
transformation. A morphism of cocones then extends to a natural transformation
of the original `EInt` diagrams: its component at `⊤` is the map of cocone
points, its finite nonnegative components are the original diagram maps, and
its remaining components are maps between zero objects.

The finite-to-top square is proved from the original cocone square. Identity
and composition retain these same components, so the construction can be
applied to an actual morphism of partial-total diagrams without defining its
spectral map through a homology comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {F G H : ℕ ⥤ C}

/-- The component of a natural transformation on the original integer zero
extensions, expressed in their existing nonnegative object coordinates. -/
def nonnegativeIntExtensionHom (α : F ⟶ G) (z : ℤ) :
    (nonnegativeIntExtension F).obj z ⟶ (nonnegativeIntExtension G).obj z :=
  if hz : 0 ≤ z then
    (nonnegativeIntObjIso F z hz).hom ≫ α.app z.toNat ≫
      (nonnegativeIntObjIso G z hz).inv
  else 0

/-- At a nonnegative integer the component is the original diagram map. -/
theorem nonnegativeIntExtensionHom_of_nonneg (α : F ⟶ G)
    (z : ℤ) (hz : 0 ≤ z) :
    nonnegativeIntExtensionHom α z =
      (nonnegativeIntObjIso F z hz).hom ≫ α.app z.toNat ≫
        (nonnegativeIntObjIso G z hz).inv := by
  rw [nonnegativeIntExtensionHom, dite_eq_left hz]

/-- At a negative integer the component is zero. -/
theorem nonnegativeIntExtensionHom_of_neg (α : F ⟶ G)
    (z : ℤ) (hz : z < 0) : nonnegativeIntExtensionHom α z = 0 := by
  rw [nonnegativeIntExtensionHom, dite_eq_right (by omega)]

/-- Naturality on the integer zero extensions follows from the original
natural transformation and the canonical object coordinates. -/
@[reassoc]
theorem nonnegativeIntExtensionHom_naturality (α : F ⟶ G)
    {a b : ℤ} (f : a ⟶ b) :
    (nonnegativeIntExtension F).map f ≫ nonnegativeIntExtensionHom α b =
      nonnegativeIntExtensionHom α a ≫ (nonnegativeIntExtension G).map f := by
  have hab : a ≤ b := leOfHom f
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := ha.trans hab
    change nonnegativeIntMap F hab ≫ nonnegativeIntExtensionHom α b =
      nonnegativeIntExtensionHom α a ≫ nonnegativeIntMap G hab
    rw [nonnegativeIntMap, dite_eq_left ha,
      nonnegativeIntExtensionHom_of_nonneg α b hb,
      nonnegativeIntExtensionHom_of_nonneg α a ha,
      nonnegativeIntMap, dite_eq_left ha]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      (((nonnegativeIntObjIso F a ha).hom ≫=
        α.naturality (homOfLE (Int.toNat_le_toNat hab))) =≫
          (nonnegativeIntObjIso G b hb).inv)
  · exact (isZero_nonnegativeIntObj_of_neg F a (by omega)).eq_of_src _ _

/-- Extend a natural transformation to the original integer zero extensions. -/
def nonnegativeIntExtensionNatTrans (α : F ⟶ G) :
    nonnegativeIntExtension F ⟶ nonnegativeIntExtension G where
  app z := nonnegativeIntExtensionHom α z
  naturality f := nonnegativeIntExtensionHom_naturality α f

/-- The extended component intertwines the original nonnegative object charts. -/
@[reassoc]
theorem nonnegativeIntExtensionNatTrans_app_comp_objIso_hom (α : F ⟶ G)
    (z : ℤ) (hz : 0 ≤ z) :
    (nonnegativeIntExtensionNatTrans α).app z ≫
        (nonnegativeIntObjIso G z hz).hom =
      (nonnegativeIntObjIso F z hz).hom ≫ α.app z.toNat := by
  change nonnegativeIntExtensionHom α z ≫ _ = _
  rw [nonnegativeIntExtensionHom_of_nonneg α z hz]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Integer extension preserves identity transformations. -/
@[simp]
theorem nonnegativeIntExtensionNatTrans_id (F : ℕ ⥤ C) :
    nonnegativeIntExtensionNatTrans (𝟙 F) = 𝟙 (nonnegativeIntExtension F) := by
  apply NatTrans.ext
  funext z
  change nonnegativeIntExtensionHom (𝟙 F) z = 𝟙 _
  by_cases hz : 0 ≤ z
  · rw [nonnegativeIntExtensionHom_of_nonneg _ z hz]
    simp only [NatTrans.id_app, Category.id_comp, Iso.hom_inv_id]
  · exact (isZero_nonnegativeIntObj_of_neg F z (by omega)).eq_of_src _ _

/-- Integer extension preserves the original composition of transformations. -/
theorem nonnegativeIntExtensionNatTrans_comp (α : F ⟶ G) (γ : G ⟶ H) :
    nonnegativeIntExtensionNatTrans (α ≫ γ) =
      nonnegativeIntExtensionNatTrans α ≫ nonnegativeIntExtensionNatTrans γ := by
  apply NatTrans.ext
  funext z
  change nonnegativeIntExtensionHom (α ≫ γ) z =
    nonnegativeIntExtensionHom α z ≫ nonnegativeIntExtensionHom γ z
  by_cases hz : 0 ≤ z
  · rw [nonnegativeIntExtensionHom_of_nonneg _ z hz,
      nonnegativeIntExtensionHom_of_nonneg _ z hz,
      nonnegativeIntExtensionHom_of_nonneg _ z hz]
    simp only [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_assoc]
  · exact (isZero_nonnegativeIntObj_of_neg F z (by omega)).eq_of_src _ _

/-- The integer extension of a morphism of cocones preserves the original
finite-to-top maps. The hypothesis is the original cocone square at each
natural index, rather than a square between completed diagrams. -/
@[reassoc]
theorem nonnegativeIntExtensionNatTrans_comp_toTop
    {X Y : C} (ι : F ⟶ (Functor.const ℕ).obj X)
    (κ : G ⟶ (Functor.const ℕ).obj Y) (α : F ⟶ G) (β : X ⟶ Y)
    (h : ∀ n, α.app n ≫ κ.app n = ι.app n ≫ β) (z : ℤ) :
    (nonnegativeIntExtensionNatTrans α).app z ≫ nonnegativeIntToTopMap G Y κ z =
      nonnegativeIntToTopMap F X ι z ≫ β := by
  by_cases hz : 0 ≤ z
  · change nonnegativeIntExtensionHom α z ≫ _ = _
    rw [nonnegativeIntExtensionHom_of_nonneg α z hz,
      nonnegativeIntToTopMap_of_nonneg G Y κ z hz,
      nonnegativeIntToTopMap_of_nonneg F X ι z hz]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      ((nonnegativeIntObjIso F z hz).hom ≫= h z.toNat)
  · exact (isZero_nonnegativeIntObj_of_neg F z (by omega)).eq_of_src _ _

/-- The component family on the original completed diagrams. Its top
component is the actual map of cocone points. -/
def nonnegativeEIntExtensionHom {X Y : C}
    (ι : F ⟶ (Functor.const ℕ).obj X) (κ : G ⟶ (Functor.const ℕ).obj Y)
    (α : F ⟶ G) (β : X ⟶ Y) (x : EInt) :
    (nonnegativeEIntExtension F X ι).obj x ⟶
      (nonnegativeEIntExtension G Y κ).obj x := by
  induction x using WithBotTop.rec with
  | bot => exact 𝟙 _
  | coe z => exact (nonnegativeIntExtensionNatTrans α).app z
  | top => exact β

/-- Extend an actual morphism of cocones to a natural transformation of the
original `EInt` extensions. No completed-diagram square is an input. -/
def nonnegativeEIntExtensionNatTrans {X Y : C}
    (ι : F ⟶ (Functor.const ℕ).obj X) (κ : G ⟶ (Functor.const ℕ).obj Y)
    (α : F ⟶ G) (β : X ⟶ Y)
    (h : ∀ n, α.app n ≫ κ.app n = ι.app n ≫ β) :
    nonnegativeEIntExtension F X ι ⟶ nonnegativeEIntExtension G Y κ where
  app x := nonnegativeEIntExtensionHom ι κ α β x
  naturality {x y} f := by
    induction x using WithBotTop.rec <;> induction y using WithBotTop.rec
    all_goals dsimp [nonnegativeEIntExtension, nonnegativeEIntExtensionHom,
      nonnegativeEIntMap, nonnegativeEIntObj]
    all_goals try simp only [Category.id_comp, Category.comp_id, zero_comp, comp_zero]
    case coe.coe a b =>
      exact (nonnegativeIntExtensionNatTrans α).naturality
        (homOfLE (show a ≤ b from by simpa using leOfHom f))
    case coe.top a =>
      exact nonnegativeIntExtensionNatTrans_comp_toTop ι κ α β h a

/-- The bottom component is the identity of the original zero object. -/
@[simp]
theorem nonnegativeEIntExtensionNatTrans_app_bot {X Y : C}
    (ι : F ⟶ (Functor.const ℕ).obj X) (κ : G ⟶ (Functor.const ℕ).obj Y)
    (α : F ⟶ G) (β : X ⟶ Y)
    (h : ∀ n, α.app n ≫ κ.app n = ι.app n ≫ β) :
    (nonnegativeEIntExtensionNatTrans ι κ α β h).app ⊥ = 𝟙 (0 : C) := rfl

/-- A finite component is the component of the original integer zero extension. -/
@[simp]
theorem nonnegativeEIntExtensionNatTrans_app_coe {X Y : C}
    (ι : F ⟶ (Functor.const ℕ).obj X) (κ : G ⟶ (Functor.const ℕ).obj Y)
    (α : F ⟶ G) (β : X ⟶ Y)
    (h : ∀ n, α.app n ≫ κ.app n = ι.app n ≫ β) (z : ℤ) :
    (nonnegativeEIntExtensionNatTrans ι κ α β h).app (z : EInt) =
      (nonnegativeIntExtensionNatTrans α).app z := rfl

/-- The top component is the original map between cocone points. -/
@[simp]
theorem nonnegativeEIntExtensionNatTrans_app_top {X Y : C}
    (ι : F ⟶ (Functor.const ℕ).obj X) (κ : G ⟶ (Functor.const ℕ).obj Y)
    (α : F ⟶ G) (β : X ⟶ Y)
    (h : ∀ n, α.app n ≫ κ.app n = ι.app n ≫ β) :
    (nonnegativeEIntExtensionNatTrans ι κ α β h).app ⊤ = β := rfl

/-- Completed cocone extension preserves the identity morphism. -/
@[simp]
theorem nonnegativeEIntExtensionNatTrans_id {X : C}
    (ι : F ⟶ (Functor.const ℕ).obj X) :
    nonnegativeEIntExtensionNatTrans ι ι (𝟙 F) (𝟙 X)
        (fun _ ↦ by simp only [NatTrans.id_app, Category.id_comp, Category.comp_id]) =
      𝟙 (nonnegativeEIntExtension F X ι) := by
  apply NatTrans.ext
  funext x
  induction x using WithBotTop.rec with
  | bot => rfl
  | coe z =>
      exact congrArg (fun η ↦ η.app z) (nonnegativeIntExtensionNatTrans_id F)
  | top => rfl

/-- The compatibility of two actual cocone morphisms supplies compatibility
of their composition; no new commuting-square hypothesis is required. -/
theorem nonnegativeEIntExtension_comp_compatibility {X Y Z : C}
    (ι : F ⟶ (Functor.const ℕ).obj X) (κ : G ⟶ (Functor.const ℕ).obj Y)
    (λ : H ⟶ (Functor.const ℕ).obj Z) (α : F ⟶ G) (γ : G ⟶ H)
    (β : X ⟶ Y) (δ : Y ⟶ Z)
    (hα : ∀ n, α.app n ≫ κ.app n = ι.app n ≫ β)
    (hγ : ∀ n, γ.app n ≫ λ.app n = κ.app n ≫ δ) (n : ℕ) :
    (α ≫ γ).app n ≫ λ.app n = ι.app n ≫ (β ≫ δ) := by
  calc
    (α ≫ γ).app n ≫ λ.app n = α.app n ≫ (γ.app n ≫ λ.app n) := by
      simp only [NatTrans.comp_app, Category.assoc]
    _ = α.app n ≫ (κ.app n ≫ δ) := α.app n ≫= hγ n
    _ = (α.app n ≫ κ.app n) ≫ δ := (Category.assoc _ _ _).symm
    _ = (ι.app n ≫ β) ≫ δ := (hα n) =≫ δ
    _ = ι.app n ≫ (β ≫ δ) := Category.assoc _ _ _

/-- Completed extension preserves composition of the original cocone
morphisms, including their actual top components. -/
theorem nonnegativeEIntExtensionNatTrans_comp {X Y Z : C}
    (ι : F ⟶ (Functor.const ℕ).obj X) (κ : G ⟶ (Functor.const ℕ).obj Y)
    (λ : H ⟶ (Functor.const ℕ).obj Z) (α : F ⟶ G) (γ : G ⟶ H)
    (β : X ⟶ Y) (δ : Y ⟶ Z)
    (hα : ∀ n, α.app n ≫ κ.app n = ι.app n ≫ β)
    (hγ : ∀ n, γ.app n ≫ λ.app n = κ.app n ≫ δ) :
    nonnegativeEIntExtensionNatTrans ι λ (α ≫ γ) (β ≫ δ)
        (nonnegativeEIntExtension_comp_compatibility ι κ λ α γ β δ hα hγ) =
      nonnegativeEIntExtensionNatTrans ι κ α β hα ≫
        nonnegativeEIntExtensionNatTrans κ λ γ δ hγ := by
  apply NatTrans.ext
  funext x
  induction x using WithBotTop.rec with
  | bot => simp only [NatTrans.comp_app, nonnegativeEIntExtensionNatTrans_app_bot,
      Category.comp_id]
  | coe z =>
      exact congrArg (fun η ↦ η.app z) (nonnegativeIntExtensionNatTrans_comp α γ)
  | top => rfl

end CategoryTheory.Functor
