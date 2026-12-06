/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelCoefficientFamily

/-!
# Universal readers of coefficient cospans

An additive reader of the mixed endpoint group descends exactly when it kills
the actual source image through the coefficient transformation. Its restrictions
along the two coefficient legs are the corresponding universal readers of the
two diagonal cokernels. The source and target Ext worlds and the reader's value
universe stay independent. No coefficient inverse or quotient algebra is used.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD uA

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (α : F ⟶ G) (X Y : C) (n : ℕ)
  {A : Type uA} [AddCommGroup A]

private theorem mixed_reader_le_ker
    (f : Ext.{eD} (F.obj X) (G.obj Y) n →+ A)
    (hf : ∀ a : Ext.{eC} X Y n,
      f ((a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n)) = 0) :
    mixedImage α X Y n ≤ f.ker := by
  rintro x ⟨a, rfl⟩
  exact hf a

/-- The unique mixed-cokernel reader induced by a source-annihilating additive reader. -/
def mixedDesc (f : Ext.{eD} (F.obj X) (G.obj Y) n →+ A)
    (hf : ∀ a : Ext.{eC} X Y n,
      f ((a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n)) = 0) :
    MixedCokernel α X Y n →+ A :=
  QuotientAddGroup.lift (mixedImage α X Y n) f (mixed_reader_le_ker α X Y n f hf)

/-- The mixed universal reader computes on actual Ext representatives. -/
@[simp]
theorem mixedDesc_mk (f : Ext.{eD} (F.obj X) (G.obj Y) n →+ A)
    (hf : ∀ a : Ext.{eC} X Y n,
      f ((a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n)) = 0)
    (z : Ext.{eD} (F.obj X) (G.obj Y) n) :
    mixedDesc α X Y n f hf (z : MixedCokernel α X Y n) = f z := rfl

/-- Its factorization through the actual mixed quotient map is the given reader. -/
theorem mixedDesc_fac (f : Ext.{eD} (F.obj X) (G.obj Y) n →+ A)
    (hf : ∀ a : Ext.{eC} X Y n,
      f ((a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n)) = 0) :
    (mixedDesc α X Y n f hf).comp (QuotientAddGroup.mk' (mixedImage α X Y n)) = f := rfl

/-- A mixed quotient reader is uniquely determined by its representative factorization. -/
theorem mixedDesc_unique (f : Ext.{eD} (F.obj X) (G.obj Y) n →+ A)
    (hf : ∀ a : Ext.{eC} X Y n,
      f ((a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n)) = 0)
    (t : MixedCokernel α X Y n →+ A)
    (ht : t.comp (QuotientAddGroup.mk' (mixedImage α X Y n)) = f) :
    t = mixedDesc α X Y n f hf := by
  ext q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  exact DFunLike.congr_fun ht z

/-- The left coefficient leg followed by the mixed reader is the ordinary universal reader. -/
theorem mixedDesc_fromLeft (f : Ext.{eD} (F.obj X) (G.obj Y) n →+ A)
    (hf : ∀ a : Ext.{eC} X Y n,
      f ((a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n)) = 0) :
    (mixedDesc α X Y n f hf).comp (fromLeft α X Y n) =
      desc F X Y n
        (f.comp ((Ext.mk₀ (α.app Y)).postcomp (F.obj X) (add_zero n))) hf := by
  ext q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  rw [fromLeft_mk, mixedDesc_mk, desc_mk]
  rfl

private theorem mixed_reader_right_kills
    (f : Ext.{eD} (F.obj X) (G.obj Y) n →+ A)
    (hf : ∀ a : Ext.{eC} X Y n,
      f ((a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n)) = 0)
    (a : Ext.{eC} X Y n) :
    (f.comp ((Ext.mk₀ (α.app X)).precomp (G.obj Y) (zero_add n)))
      (a.mapExactFunctor G) = 0 := by
  change f ((Ext.mk₀ (α.app X)).comp (a.mapExactFunctor G) (zero_add n)) = 0
  rw [← Ext.mapExactFunctor_comp_mk₀_natTransApp a α]
  exact hf a

/-- The other coefficient leg gives the same actual source-annihilating universal construction. -/
theorem mixedDesc_fromRight (f : Ext.{eD} (F.obj X) (G.obj Y) n →+ A)
    (hf : ∀ a : Ext.{eC} X Y n,
      f ((a.mapExactFunctor F).comp (Ext.mk₀ (α.app Y)) (add_zero n)) = 0) :
    (mixedDesc α X Y n f hf).comp (fromRight α X Y n) =
      desc G X Y n
        (f.comp ((Ext.mk₀ (α.app X)).precomp (G.obj Y) (zero_add n)))
        (mixed_reader_right_kills α X Y n f hf) := by
  ext q
  refine QuotientAddGroup.induction_on q (fun z => ?_)
  rw [fromRight_mk, mixedDesc_mk, desc_mk]
  rfl

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
