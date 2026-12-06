/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernel
public import Mathlib.Algebra.Category.Grp.Kernels

/-!
# Universal readers of Ext-image cokernels

An additive reader of the target Ext group descends precisely when it kills
the classes mapped from the source category. The resulting reader is unique.
The quotient is also the categorical cokernel of the inclusion of the actual
image subgroup. This formulation keeps the source and target Ext universes
independent: the image subgroup lives in the target universe, even when the
source Ext group lives in another universe.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD uA

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (X Y : C) (n : ℕ)
  {A : Type uA} [AddCommGroup A]

private theorem source_reader_le_ker
    (f : Ext.{eD} (F.obj X) (F.obj Y) n →+ A)
    (hf : ∀ z : Ext.{eC} X Y n, f (z.mapExactFunctor F) = 0) :
    image F X Y n ≤ f.ker := by
  rintro x ⟨z, rfl⟩
  exact hf z

/-- The reader induced by an additive map killing every actual source class. -/
def desc (f : Ext.{eD} (F.obj X) (F.obj Y) n →+ A)
    (hf : ∀ z : Ext.{eC} X Y n, f (z.mapExactFunctor F) = 0) :
    Cokernel F X Y n →+ A :=
  QuotientAddGroup.lift (image F X Y n) f (source_reader_le_ker F X Y n f hf)

/-- The universal reader computes on a representative by the original reader. -/
@[simp]
theorem desc_mk (f : Ext.{eD} (F.obj X) (F.obj Y) n →+ A)
    (hf : ∀ z : Ext.{eC} X Y n, f (z.mapExactFunctor F) = 0)
    (a : Ext.{eD} (F.obj X) (F.obj Y) n) :
    desc F X Y n f hf (a : Cokernel F X Y n) = f a := rfl

/-- The induced reader factors the original reader through the quotient map. -/
theorem desc_fac (f : Ext.{eD} (F.obj X) (F.obj Y) n →+ A)
    (hf : ∀ z : Ext.{eC} X Y n, f (z.mapExactFunctor F) = 0) :
    (desc F X Y n f hf).comp (QuotientAddGroup.mk' (image F X Y n)) = f := rfl

/-- A reader of the quotient is determined by its values on actual Ext representatives. -/
theorem hom_ext {f g : Cokernel F X Y n →+ A}
    (h : f.comp (QuotientAddGroup.mk' (image F X Y n)) =
      g.comp (QuotientAddGroup.mk' (image F X Y n))) : f = g := by
  ext q
  refine QuotientAddGroup.induction_on q (fun a => ?_)
  exact DFunLike.congr_fun h a

/-- The induced reader is the unique additive map with the required factorization. -/
theorem desc_unique (f : Ext.{eD} (F.obj X) (F.obj Y) n →+ A)
    (hf : ∀ z : Ext.{eC} X Y n, f (z.mapExactFunctor F) = 0)
    (g : Cokernel F X Y n →+ A)
    (hg : g.comp (QuotientAddGroup.mk' (image F X Y n)) = f) :
    g = desc F X Y n f hf :=
  hom_ext F X Y n (hg.trans (desc_fac F X Y n f hf).symm)

/-- The additive subgroup of readers killing the source image. -/
def annihilatingReaders : AddSubgroup (Ext.{eD} (F.obj X) (F.obj Y) n →+ A) where
  carrier := {f | ∀ z : Ext.{eC} X Y n, f (z.mapExactFunctor F) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg z
    simp only [AddMonoidHom.add_apply, hf z, hg z, add_zero]
  neg_mem' := by
    intro f hf z
    simp only [AddMonoidHom.neg_apply, hf z, neg_zero]

/-- Quotient readers and source-annihilating target readers are canonically additively equivalent. -/
def homAddEquiv : (Cokernel F X Y n →+ A) ≃+ annihilatingReaders F X Y n where
  toFun g := ⟨g.comp (QuotientAddGroup.mk' (image F X Y n)), by
    intro z
    have hz : (z.mapExactFunctor F : Cokernel F X Y n) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨z, rfl⟩
    change g (z.mapExactFunctor F : Cokernel F X Y n) = 0
    rw [hz, g.map_zero]⟩
  invFun f := desc F X Y n f.1 f.2
  left_inv g := by
    apply hom_ext F X Y n
    rfl
  right_inv f := by
    apply Subtype.ext
    rfl
  map_add' f g := by
    apply Subtype.ext
    ext a
    rfl

/-- The actual image subgroup inclusion, with no change to either Ext universe. -/
def imageInclusion : AddCommGrpCat.of (image F X Y n) ⟶
    AddCommGrpCat.of (Ext.{eD} (F.obj X) (F.obj Y) n) :=
  AddCommGrpCat.ofHom (image F X Y n).subtype

private theorem imageInclusion_quotient :
    imageInclusion F X Y n ≫
      AddCommGrpCat.ofHom (QuotientAddGroup.mk' (image F X Y n)) = 0 := by
  ext a
  exact (QuotientAddGroup.eq_zero_iff _).mpr a.property

/-- The quotient cofork of the source-image inclusion. -/
def imageCofork : CokernelCofork (imageInclusion F X Y n) :=
  CokernelCofork.ofπ
    (AddCommGrpCat.ofHom (QuotientAddGroup.mk' (image F X Y n)))
    (imageInclusion_quotient F X Y n)

/-- The explicit image quotient is a categorical cokernel, proved from its actual universal reader. -/
def imageCoforkIsColimit : IsColimit (imageCofork F X Y n) := by
  refine CokernelCofork.IsColimit.ofπ _ _ ?_ ?_ ?_
  · intro W f hf
    exact AddCommGrpCat.ofHom (desc F X Y n f.hom (fun z => by
      have hz : z.mapExactFunctor F ∈ image F X Y n := ⟨z, rfl⟩
      have h := ConcreteCategory.congr_hom hf ⟨z.mapExactFunctor F, hz⟩
      exact h))
  · intro W f hf
    ext a
    rfl
  · intro W f hf g hg
    apply AddCommGrpCat.Hom.ext
    exact desc_unique F X Y n f.hom (fun z => by
      have hz : z.mapExactFunctor F ∈ image F X Y n := ⟨z, rfl⟩
      exact ConcreteCategory.congr_hom hf ⟨z.mapExactFunctor F, hz⟩)
      g.hom (by
        ext a
        exact ConcreteCategory.congr_hom hg a)

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
