/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Ext retractions induced by sections of diagram indices

An index functor `u : I ⥤ J` with a section `v : J ⥤ I` and an actual
isomorphism `v ⋙ u ≅ 𝟭 J` gives a retraction on every Ext group of diagrams.
Precomposition is exact by native pointwise limits and colimits. The reader
first restricts along `v` and then uses the supplied index isomorphism on
the two coefficient diagrams. Its composite with restriction along `u` is
the identity, so the latter map is injective in every degree.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups and their computation by resolutions
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uI vI uJ vJ uC vC eI eJ

namespace CategoryTheory.DiagramSectionExt

variable {I : Type uI} [Category.{vI} I] {J : Type uJ} [Category.{vJ} J]
  (C : Type uC) [Category.{vC} C]
  (u : I ⥤ J) (v : J ⥤ I) (h : v ⋙ u ≅ 𝟭 J)

local notation "Ru" => (Functor.whiskeringLeft I J C).obj u
local notation "Rv" => (Functor.whiskeringLeft J I C).obj v

/-- The actual section of the index identifies the twice-restricted diagram
with the original one. The components come from whiskering the given index
isomorphism, not from a chosen Ext or resolution comparison. -/
def retractionIso : Ru ⋙ Rv ≅ 𝟭 (J ⥤ C) :=
  NatIso.ofComponents (fun X =>
      (Functor.associator v u X).symm ≪≫ isoWhiskerRight h X ≪≫ X.leftUnitor)
    (by
      intro X Y f
      ext j
      change f.app (u.obj (v.obj j)) ≫ Y.map (h.hom.app j) =
        X.map (h.hom.app j) ≫ f.app j
      exact (f.naturality (h.hom.app j)).symm)

variable [Abelian C] [HasExt.{eJ} (J ⥤ C)] [HasExt.{eI} (I ⥤ C)]

/-- Restrict an Ext class along the section and transport its endpoints
through the actual index retraction. Both Ext universes are independent. -/
def extRetraction (X Y : J ⥤ C) (n : ℕ) :
    Ext.{eI} (Ru.obj X) (Ru.obj Y) n →+ Ext.{eJ} X Y n :=
  ((Ext.mk₀ ((retractionIso C u v h).hom.app Y)).postcomp X (add_zero n)).comp
    (((Ext.mk₀ ((retractionIso C u v h).inv.app X)).precomp (Rv.obj (Ru.obj Y))
      (zero_add n)).comp (Rv.mapExtAddHom (Ru.obj X) (Ru.obj Y) n))

@[simp]
theorem extRetraction_apply (X Y : J ⥤ C) (n : ℕ)
    (z : Ext.{eI} (Ru.obj X) (Ru.obj Y) n) :
    extRetraction C u v h X Y n z =
      ((Ext.mk₀ ((retractionIso C u v h).inv.app X)).comp
        (z.mapExactFunctor Rv) (zero_add n)).comp
          (Ext.mk₀ ((retractionIso C u v h).hom.app Y)) (add_zero n) := rfl

/-- The index-section reader is a left inverse to the native Ext map of
precomposition in every natural degree. -/
theorem extRetraction_map_precomp (X Y : J ⥤ C) (n : ℕ) (z : Ext.{eJ} X Y n) :
    extRetraction C u v h X Y n (z.mapExactFunctor Ru) = z := by
  rw [extRetraction_apply, ← Ext.comp_mapExactFunctor,
    Ext.comp_assoc_of_third_deg_zero,
    Ext.mapExactFunctor_comp_mk₀_natTransApp z (retractionIso C u v h).hom,
    Ext.id_mapExactFunctor, ← Ext.comp_assoc_of_second_deg_zero]
  simp only [Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app, Ext.mk₀_id_comp]

/-- A section of the index gives injectivity of the diagram restriction map
on every Ext group. No preservation-of-injectives assumption is needed. -/
theorem precomp_mapExt_injective (X Y : J ⥤ C) (n : ℕ) :
    Function.Injective (Ru.mapExtAddHom X Y n) := by
  intro z z' hz
  have he := congrArg (extRetraction C u v h X Y n) hz
  simpa only [Functor.mapExtAddHom_apply, extRetraction_map_precomp] using he

/-- The section reader preserves the actual graded Yoneda product, including
classes that need not themselves come from restriction along `u`. -/
theorem extRetraction_comp {X Y Z : J ⥤ C} {a b c : ℕ}
    (α : Ext.{eI} (Ru.obj X) (Ru.obj Y) a)
    (β : Ext.{eI} (Ru.obj Y) (Ru.obj Z) b) (hab : a + b = c) :
    extRetraction C u v h X Z c (α.comp β hab) =
      (extRetraction C u v h X Y a α).comp
        (extRetraction C u v h Y Z b β) hab := by
  let x := Ext.mk₀ ((retractionIso C u v h).inv.app X)
  let y := Ext.mk₀ ((retractionIso C u v h).hom.app Y)
  let y' := Ext.mk₀ ((retractionIso C u v h).inv.app Y)
  let z := Ext.mk₀ ((retractionIso C u v h).hom.app Z)
  let α' := α.mapExactFunctor Rv
  let β' := β.mapExactFunctor Rv
  rw [extRetraction_apply, Ext.mapExactFunctor_comp,
    extRetraction_apply, extRetraction_apply]
  change (x.comp (α'.comp β' hab) (zero_add c)).comp z (add_zero c) =
    ((x.comp α' (zero_add a)).comp y (add_zero a)).comp
      ((y'.comp β' (zero_add b)).comp z (add_zero b)) hab
  symm
  rw [← Ext.comp_assoc_of_third_deg_zero
      ((x.comp α' (zero_add a)).comp y (add_zero a))
      (y'.comp β' (zero_add b)) z hab,
    Ext.comp_assoc_of_second_deg_zero (x.comp α' (zero_add a)) y
      (y'.comp β' (zero_add b)) hab,
    ← Ext.comp_assoc_of_second_deg_zero y y' β' (zero_add b)]
  simp only [y, y', Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app, Ext.mk₀_id_comp]
  rw [Ext.comp_assoc x α' β' (zero_add a) hab (by simpa only [zero_add] using hab)]

/-- A morphism between two index sections over `𝟭 J` identifies their Ext
readers. The index square is an actual compatibility of the given sections;
the morphism need not be an isomorphism in `I`. -/
theorem extRetraction_eq_of_section_map
    (v₀ v₁ : J ⥤ I) (h₀ : v₀ ⋙ u ≅ 𝟭 J) (h₁ : v₁ ⋙ u ≅ 𝟭 J)
    (α : v₀ ⟶ v₁) (hα : Functor.whiskerRight α u ≫ h₁.hom = h₀.hom)
    (X Y : J ⥤ C) (n : ℕ) (z : Ext.{eI} (Ru.obj X) (Ru.obj Y) n) :
    extRetraction C u v₀ h₀ X Y n z = extRetraction C u v₁ h₁ X Y n z := by
  let R₀ := (Functor.whiskeringLeft J I C).obj v₀
  let R₁ := (Functor.whiskeringLeft J I C).obj v₁
  let τ := (Functor.whiskeringLeft J I C).map α
  let e₀ := retractionIso C u v₀ h₀
  let e₁ := retractionIso C u v₁ h₁
  have he : ∀ Z : J ⥤ C, τ.app (Ru.obj Z) ≫ e₁.hom.app Z = e₀.hom.app Z := by
    intro Z
    ext j
    dsimp [τ, e₀, e₁, retractionIso]
    simp only [Category.id_comp, Category.comp_id, ← Functor.map_comp]
    exact congrArg Z.map (NatTrans.congr_app hα j)
  have hi : e₀.inv.app X ≫ τ.app (Ru.obj X) = e₁.inv.app X := by
    rw [← cancel_mono (e₁.hom.app X)]
    simp only [Category.assoc, he, Iso.inv_hom_id_app]
  let x₀ := Ext.mk₀ (e₀.inv.app X)
  let x₁ := Ext.mk₀ (e₁.inv.app X)
  let y₀ := Ext.mk₀ (e₀.hom.app Y)
  let y₁ := Ext.mk₀ (e₁.hom.app Y)
  let tx := Ext.mk₀ (τ.app (Ru.obj X))
  let ty := Ext.mk₀ (τ.app (Ru.obj Y))
  let z₀ := z.mapExactFunctor R₀
  let z₁ := z.mapExactFunctor R₁
  have hy : y₀ = ty.comp y₁ (zero_add 0) := by
    simp only [y₀, ty, y₁, Ext.mk₀_comp_mk₀, he]
  have hx : x₀.comp tx (zero_add 0) = x₁ := by
    simp only [x₀, tx, x₁, Ext.mk₀_comp_mk₀, hi]
  have hn : z₀.comp ty (add_zero n) = tx.comp z₁ (zero_add n) :=
    Ext.mapExactFunctor_comp_mk₀_natTransApp z τ
  rw [extRetraction_apply, extRetraction_apply]
  change (x₀.comp z₀ (zero_add n)).comp y₀ (add_zero n) =
    (x₁.comp z₁ (zero_add n)).comp y₁ (add_zero n)
  calc
    _ = ((x₀.comp z₀ (zero_add n)).comp ty (add_zero n)).comp y₁ (add_zero n) := by
      rw [hy, ← Ext.comp_assoc_of_third_deg_zero
        (x₀.comp z₀ (zero_add n)) ty y₁ (add_zero n)]
    _ = (x₀.comp (z₀.comp ty (add_zero n)) (zero_add n)).comp y₁ (add_zero n) := by
      rw [Ext.comp_assoc_of_third_deg_zero x₀ z₀ ty (zero_add n)]
    _ = (x₀.comp (tx.comp z₁ (zero_add n)) (zero_add n)).comp y₁ (add_zero n) := by
      rw [hn]
    _ = ((x₀.comp tx (zero_add 0)).comp z₁ (zero_add n)).comp y₁ (add_zero n) := by
      rw [← Ext.comp_assoc_of_second_deg_zero x₀ tx z₁ (zero_add n)]
    _ = _ := by rw [hx]

end CategoryTheory.DiagramSectionExt
