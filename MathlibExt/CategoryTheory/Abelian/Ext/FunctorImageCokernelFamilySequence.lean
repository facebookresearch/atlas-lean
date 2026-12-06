/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelFamilyActions
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The canonical short exact Ext-image family

The actual image subgroup, target Ext group and image cokernel form a short
exact sequence of endpoint families. The inclusion is monic, the quotient
projection is epic, and the existing universal cokernel proves exactness.
No splitting of this sequence is assumed.

Every graded source class acts on all three terms. The resulting morphism of
evaluated short exact sequences uses the native Ext action in the middle,
its earned restriction to the image and the natural quotient action. Both
endpoint actions retain their actual source degrees and endpoint order.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem imageFamily_mono (n : ℕ) : Mono (imageFamilyInclusion F n) := by
  constructor
  intro W f g h
  ext P x
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.app P) h) x

private theorem familyProjection_epi (n : ℕ) : Epi (familyProjection F n) := by
  constructor
  intro W f g h
  ext P q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.app P) h) a

private theorem imageFamily_projection_zero (n : ℕ) :
    imageFamilyInclusion F n ≫ familyProjection F n = 0 := by
  ext P a
  exact (QuotientAddGroup.eq_zero_iff _).mpr a.property

/-- The actual image, target Ext and quotient form the canonical short complex of families. -/
def familySequence (n : ℕ) : ShortComplex (Cᵒᵖ × C ⥤ AddCommGrpCat.{eD}) :=
  ShortComplex.mk (imageFamilyInclusion F n) (familyProjection F n)
    (imageFamily_projection_zero F n)

/-- The image family embeds, the quotient family is its cokernel, and the full family sequence is short exact. -/
theorem familySequence_shortExact (n : ℕ) : (familySequence F n).ShortExact where
  mono_f := imageFamily_mono F n
  exact := ShortComplex.exact_of_g_is_cokernel _ (familyCoforkIsColimit F n)
  epi_g := familyProjection_epi F n

private def postImage {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    image F X Y n →+ image F X Z m :=
  AddMonoidHom.codRestrict
    (((γ.mapExactFunctor F).postcomp (F.obj X) h).comp (image F X Y n).subtype)
    (image F X Z m)
    (fun x => image_postcomp F γ h x.property)

private def preImage {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m) :
    image F X Y n →+ image F W Y m :=
  AddMonoidHom.codRestrict
    (((φ.mapExactFunctor F).precomp (F.obj Y) h).comp (image F X Y n).subtype)
    (image F W Y m)
    (fun x => image_precomp F φ h x.property)

/-- A right source class acts on the entire canonical image sequence at the actual two endpoints. -/
def postSequenceMap {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) :
    (familySequence F n).map
        ((evaluation (Cᵒᵖ × C) AddCommGrpCat.{eD}).obj (Opposite.op X, Y)) ⟶
      (familySequence F m).map
        ((evaluation (Cᵒᵖ × C) AddCommGrpCat.{eD}).obj (Opposite.op X, Z)) where
  τ₁ := AddCommGrpCat.ofHom (postImage F γ h)
  τ₂ := AddCommGrpCat.ofHom ((γ.mapExactFunctor F).postcomp (F.obj X) h)
  τ₃ := (postActionFamily F γ h).app (Opposite.op X)
  comm₁₂ := by
    ext x
    rfl
  comm₂₃ := by
    ext a
    rfl

/-- A left source class acts on the canonical image sequence in its contravariant endpoint order. -/
def preSequenceMap {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m) :
    (familySequence F n).map
        ((evaluation (Cᵒᵖ × C) AddCommGrpCat.{eD}).obj (Opposite.op X, Y)) ⟶
      (familySequence F m).map
        ((evaluation (Cᵒᵖ × C) AddCommGrpCat.{eD}).obj (Opposite.op W, Y)) where
  τ₁ := AddCommGrpCat.ofHom (preImage F φ h)
  τ₂ := AddCommGrpCat.ofHom ((φ.mapExactFunctor F).precomp (F.obj Y) h)
  τ₃ := (preActionFamily F φ h).app Y
  comm₁₂ := by
    ext x
    rfl
  comm₂₃ := by
    ext a
    rfl

/-- The right action on the middle term is the actual native Yoneda product. -/
@[simp]
theorem postSequenceMap_middle {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m)
    (a : Ext.{eD} (F.obj X) (F.obj Y) n) :
    (postSequenceMap F γ h).τ₂.hom a = a.comp (γ.mapExactFunctor F) h := rfl

/-- The left action on the middle term is the actual native product in the opposite endpoint order. -/
@[simp]
theorem preSequenceMap_middle {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m)
    (a : Ext.{eD} (F.obj X) (F.obj Y) n) :
    (preSequenceMap F φ h).τ₂.hom a = (φ.mapExactFunctor F).comp a h := rfl

/-- Quotient values of the sequence action are the existing graded source action values. -/
@[simp]
theorem postSequenceMap_quotient {X Y Z : C} {n d m : ℕ}
    (γ : Ext.{eC} Y Z d) (h : n + d = m) (q : Cokernel F X Y n) :
    (postSequenceMap F γ h).τ₃.hom q = postFromSource F γ h q := rfl

/-- The other quotient value is the existing contravariant graded source action. -/
@[simp]
theorem preSequenceMap_quotient {W X Y : C} {d n m : ℕ}
    (φ : Ext.{eC} W X d) (h : d + n = m) (q : Cokernel F X Y n) :
    (preSequenceMap F φ h).τ₃.hom q = preFromSource F φ h q := rfl

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
