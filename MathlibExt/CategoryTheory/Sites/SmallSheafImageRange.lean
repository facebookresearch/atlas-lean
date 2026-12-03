/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Adapted from `SyntheticGeometry/Topos/SmallSheafImageRange.lean` (Apache License 2.0).
Authors: @toskua
-/

module

public import Mathlib.CategoryTheory.Subobject.Classifier.Defs
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.Logic.Small.Basic

/-!
# Small selections from arbitrary sheaf families

The selected family consists of original domains and original arrows. Its
index is a small model of the range of the original image subobjects. Equal
image subobjects supply actual image-domain isomorphisms over the fixed
target, which preserve joint epimorphy. The domains remain the selected
original domains, and the original indexing type has no size hypothesis.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory

universe s t v u

/-- A classifier bounds the subobjects by the actual characteristic-map hom set.
This is a local dictionary constructor, rather than a new global instance. -/
theorem smallSubobjectOfClassifier
    {D : Type u} [Category.{v} D] [HasPullbacks D]
    [HasSubobjectClassifier D] [LocallySmall.{s} D] (X : D) :
    Small.{s} (Subobject X) := by
  let c : Subobject.Classifier D := HasSubobjectClassifier.exists_classifier.some
  let e : (X ⟶ c.Ω) ≃ Subobject X := c.representableBy.homEquiv
  exact small_of_injective e.symm.injective

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {I : Type t} {X : Sheaf J (Type s)}

/-- A small image-range selection retaining the original family domains. -/
structure SheafImageRangeSelection
    (U : I → Sheaf J (Type s)) (p : (i : I) → U i ⟶ X) where
  Index : Type s
  select : Index → I
  index : I → Index
  image_eq : ∀ i : I,
    Subobject.mk (Sheaf.imageι (p i)) =
      Subobject.mk (Sheaf.imageι (p (select (index i))))

/-- Select one original arrow for each image subobject, with no bound on `I`. -/
def sheafImageRangeSelection
    (U : I → Sheaf J (Type s)) (p : (i : I) → U i ⟶ X)
    [Small.{s} (Subobject X)] : SheafImageRangeSelection U p := by
  let image : I → Subobject X := fun i ↦ Subobject.mk (Sheaf.imageι (p i))
  let R := {a : Subobject X // a ∈ Set.range image}
  let K := Shrink.{s} R
  let q : K → R := (equivShrink R).symm
  let select : K → I := fun k ↦ Classical.choose (q k).property
  let index : I → K := fun i ↦ (equivShrink R) ⟨image i, ⟨i, rfl⟩⟩
  refine ⟨K, select, index, ?_⟩
  intro i
  have hselect : image (select (index i)) = (q (index i)).val :=
    Classical.choose_spec (q (index i)).property
  have hindex : (q (index i)).val = image i :=
    congrArg Subtype.val ((equivShrink R).symm_apply_apply ⟨image i, ⟨i, rfl⟩⟩)
  exact (hselect.trans hindex).symm

namespace SheafImageRangeSelection

variable {U : I → Sheaf J (Type s)} {p : (i : I) → U i ⟶ X}
variable (S : SheafImageRangeSelection U p)

/-- The small family has precisely the original domains chosen by `select`. -/
def objects : S.Index → Sheaf J (Type s) := fun k ↦ U (S.select k)

/-- Its arrows are the same original arrows, without replacing their domains by images. -/
def arrows : (k : S.Index) → S.objects k ⟶ X := fun k ↦ p (S.select k)

/-- The small and original families have equal ranges of actual image subobjects. -/
theorem image_range :
    Set.range (fun k : S.Index ↦ Subobject.mk (Sheaf.imageι (S.arrows k))) =
      Set.range (fun i : I ↦ Subobject.mk (Sheaf.imageι (p i))) := by
  ext a
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨S.select k, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨S.index i, (S.image_eq i).symm⟩

/-- The original and selected image domains are actually isomorphic over `X`. -/
def imageIso (i : I) :
    Sheaf.image (p i) ≅ Sheaf.image (S.arrows (S.index i)) :=
  Subobject.isoOfMkEqMk (Sheaf.imageι (p i))
    (Sheaf.imageι (S.arrows (S.index i))) (S.image_eq i)

theorem imageIso_hom_comp (i : I) :
    (S.imageIso i).hom ≫ Sheaf.imageι (S.arrows (S.index i)) = Sheaf.imageι (p i) := by
  exact Subobject.ofMkLEMk_comp (S.image_eq i).le

theorem imageIso_inv_comp (i : I) :
    (S.imageIso i).inv ≫ Sheaf.imageι (p i) = Sheaf.imageι (S.arrows (S.index i)) := by
  exact Subobject.ofMkLEMk_comp (S.image_eq i).ge

/-- Joint epimorphy is preserved by the small selection of original family domains. -/
theorem hom_ext
    (hjoint : ∀ (Z : Sheaf J (Type s)) (f g : X ⟶ Z),
      (∀ i : I, p i ≫ f = p i ≫ g) → f = g)
    {Z : Sheaf J (Type s)} (f g : X ⟶ Z)
    (hfg : ∀ k : S.Index, S.arrows k ≫ f = S.arrows k ≫ g) : f = g := by
  apply hjoint Z f g
  intro i
  have hselected :
      Sheaf.imageι (S.arrows (S.index i)) ≫ f =
        Sheaf.imageι (S.arrows (S.index i)) ≫ g := by
    apply (cancel_epi (Sheaf.toImage (S.arrows (S.index i)))).1
    simpa only [← Category.assoc, Sheaf.toImage_ι] using hfg (S.index i)
  have himage : Sheaf.imageι (p i) ≫ f = Sheaf.imageι (p i) ≫ g := by
    simpa only [← Category.assoc, imageIso_hom_comp] using
      congrArg (fun h ↦ (S.imageIso i).hom ≫ h) hselected
  simpa only [← Category.assoc, Sheaf.toImage_ι] using
    congrArg (fun h ↦ Sheaf.toImage (p i) ≫ h) himage

/-- The genuine small coproduct desc is epic whenever the original family is jointly epic. -/
theorem epi_sigmaDesc [HasCoproduct S.objects]
    (hjoint : ∀ (Z : Sheaf J (Type s)) (f g : X ⟶ Z),
      (∀ i : I, p i ≫ f = p i ≫ g) → f = g) :
    Epi (Sigma.desc S.arrows) := by
  constructor
  intro Z f g hfg
  apply S.hom_ext hjoint f g
  intro k
  simpa only [← Category.assoc, Sigma.ι_comp_desc] using
    congrArg (fun h ↦ Sigma.ι S.objects k ≫ h) hfg

/-- An original effective covering family supplies joint epimorphy without a size premise. -/
theorem epi_sigmaDesc_of_effectiveEpiFamily
    [EffectiveEpiFamily U p] [HasCoproduct S.objects] :
    Epi (Sigma.desc S.arrows) :=
  S.epi_sigmaDesc (fun _ f g h ↦ EffectiveEpiFamily.hom_ext U p f g h)

end SheafImageRangeSelection

end CategoryTheory
