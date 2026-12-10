/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.YonedaDeltaFunctor
public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.DimensionShift
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Positive Ext dimension shifts with the actual Yoneda map

For a short exact sequence with projective middle object, the native Yoneda
boundary is an isomorphism in positive degrees. The existing general
δ-functor dimension-shift theorem is applied to the native Ext δ-functor;
no boundary isomorphism is supplied as data.

The forward map is literal composition with the native extension class.
Coefficient maps and actual maps of short exact sequences preserve this
isomorphism. The native signed contravariant boundary remains distinct.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The native opposite short exact sequence, as an object of its full category. -/
abbrev oppositeSequence {S : ShortComplex C} (hS : S.ShortExact) :
    ShortComplex.ShortExactSequences Cᵒᵖ := ⟨S.op, hS.op⟩

/-- Native positive Ext vanishes on an actual projective source object. -/
theorem isZero_contravariantFunctor_projective_succ (P Y : C) [Projective P] (n : ℕ) :
    IsZero ((contravariantFunctor Y (n + 1)).obj (op P)) := by
  rw [IsZero.iff_id_eq_zero]
  ext x
  change x = 0
  exact Ext.eq_zero_of_projective x

/-- The actual positive Yoneda boundary is an isomorphism, by native Ext exactness
and the existing general δ-functor dimension-shift API. -/
def yonedaDimensionShiftIso {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) :
    AddCommGrpCat.of (Ext S.X₁ Y (n + 1)) ≅ AddCommGrpCat.of (Ext S.X₃ Y (n + 2)) :=
  (yonedaDeltaFunctor Y).connectingIsoOfIsZeroMiddle (n + 1) (oppositeSequence hS)
    (isZero_contravariantFunctor_projective_succ S.X₂ Y n)
    (isZero_contravariantFunctor_projective_succ S.X₂ Y (n + 1))

/-- The dimension-shift isomorphism has the actual native precomposition as its forward map. -/
@[simp]
theorem yonedaDimensionShiftIso_hom {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) :
    (yonedaDimensionShiftIso hS Y n).hom =
      AddCommGrpCat.ofHom (hS.extClass.precomp Y (Nat.add_comm 1 (n + 1))) :=
  (yonedaDeltaFunctor Y).connectingIsoOfIsZeroMiddle_hom (n + 1) (oppositeSequence hS)
    (isZero_contravariantFunctor_projective_succ S.X₂ Y n)
    (isZero_contravariantFunctor_projective_succ S.X₂ Y (n + 1))

/-- The same native dimension shift, as an additive equivalence of Ext groups. -/
def yonedaDimensionShiftEquiv {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) :
    Ext S.X₁ Y (n + 1) ≃+ Ext S.X₃ Y (n + 2) :=
  (yonedaDimensionShiftIso hS Y n).addCommGroupIsoToAddEquiv

/-- Literal evaluation of the additive dimension-shift equivalence. -/
@[simp]
theorem yonedaDimensionShiftEquiv_apply {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) (x : Ext S.X₁ Y (n + 1)) :
    yonedaDimensionShiftEquiv hS Y n x = hS.extClass.comp x (Nat.add_comm 1 (n + 1)) := by
  change (yonedaDimensionShiftIso hS Y n).hom.hom x = _
  rw [yonedaDimensionShiftIso_hom]
  rfl

/-- Inverting the native additive equivalence gives an actual Yoneda preimage. -/
@[simp]
theorem yonedaDimensionShiftEquiv_comp_symm {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) (x : Ext S.X₃ Y (n + 2)) :
    hS.extClass.comp ((yonedaDimensionShiftEquiv hS Y n).symm x)
        (Nat.add_comm 1 (n + 1)) = x := by
  rw [← yonedaDimensionShiftEquiv_apply]
  exact (yonedaDimensionShiftEquiv hS Y n).apply_symm_apply x

/-- Actual positive Yoneda composition is injective. -/
theorem yoneda_precomp_injective {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) :
    Function.Injective (hS.extClass.precomp Y (Nat.add_comm 1 (n + 1))) := by
  intro x y hxy
  apply (yonedaDimensionShiftEquiv hS Y n).injective
  simpa only [yonedaDimensionShiftEquiv_apply] using hxy

/-- Actual positive Yoneda composition is surjective. -/
theorem yoneda_precomp_surjective {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) :
    Function.Surjective (hS.extClass.precomp Y (Nat.add_comm 1 (n + 1))) := by
  intro x
  exact ⟨(yonedaDimensionShiftEquiv hS Y n).symm x,
    yonedaDimensionShiftEquiv_comp_symm hS Y n x⟩

/-- Actual positive Yoneda composition is bijective. -/
theorem yoneda_precomp_bijective {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) :
    Function.Bijective (hS.extClass.precomp Y (Nat.add_comm 1 (n + 1))) :=
  ⟨yoneda_precomp_injective hS Y n, yoneda_precomp_surjective hS Y n⟩

/-- Every actual coefficient map commutes with the positive dimension shift. -/
@[reassoc]
theorem yonedaDimensionShiftIso_coefficient_naturality {S : ShortComplex C}
    (hS : S.ShortExact) [Projective S.X₂] {Y Y' : C} (g : Y ⟶ Y') (n : ℕ) :
    (extFunctorObj S.X₁ (n + 1)).map g ≫ (yonedaDimensionShiftIso hS Y' n).hom =
      (yonedaDimensionShiftIso hS Y n).hom ≫ (extFunctorObj S.X₃ (n + 2)).map g := by
  rw [yonedaDimensionShiftIso_hom, yonedaDimensionShiftIso_hom]
  ext x
  change hS.extClass.comp (x.comp (Ext.mk₀ g) (add_zero (n + 1)))
      (Nat.add_comm 1 (n + 1)) =
    (hS.extClass.comp x (Nat.add_comm 1 (n + 1))).comp (Ext.mk₀ g) (add_zero (n + 2))
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

/-- The actual positive boundary is a natural isomorphism of coefficient Ext functors. -/
def yonedaDimensionShiftNatIso {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (n : ℕ) :
    extFunctorObj S.X₁ (n + 1) ≅ extFunctorObj S.X₃ (n + 2) :=
  NatIso.ofComponents (fun Y => yonedaDimensionShiftIso hS Y n)
    (fun {_ _} g => yonedaDimensionShiftIso_coefficient_naturality hS g n)

/-- The full coefficient natural isomorphism retains the literal native component. -/
@[simp]
theorem yonedaDimensionShiftNatIso_hom_app {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) :
    (yonedaDimensionShiftNatIso hS n).hom.app Y = (yonedaDimensionShiftIso hS Y n).hom := rfl

/-- Inverse coefficient naturality retains the same actual Ext map. -/
@[reassoc]
theorem yonedaDimensionShiftIso_inv_coefficient_naturality {S : ShortComplex C}
    (hS : S.ShortExact) [Projective S.X₂] {Y Y' : C} (g : Y ⟶ Y') (n : ℕ) :
    (extFunctorObj S.X₃ (n + 2)).map g ≫ (yonedaDimensionShiftIso hS Y' n).inv =
      (yonedaDimensionShiftIso hS Y n).inv ≫ (extFunctorObj S.X₁ (n + 1)).map g :=
  (yonedaDimensionShiftNatIso hS n).inv.naturality g

/-- Actual maps of short exact sequences commute with the positive dimension shift. -/
@[reassoc]
theorem yonedaDimensionShiftIso_sequence_naturality {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) [Projective S.X₂] [Projective T.X₂]
    (φ : S ⟶ T) (Y : C) (n : ℕ) :
    AddCommGrpCat.ofHom ((Ext.mk₀ φ.τ₁).precomp Y (zero_add (n + 1))) ≫
        (yonedaDimensionShiftIso hS Y n).hom =
      (yonedaDimensionShiftIso hT Y n).hom ≫
        AddCommGrpCat.ofHom ((Ext.mk₀ φ.τ₃).precomp Y (zero_add (n + 2))) := by
  rw [yonedaDimensionShiftIso_hom, yonedaDimensionShiftIso_hom]
  ext x
  change hS.extClass.comp ((Ext.mk₀ φ.τ₁).comp x (zero_add (n + 1)))
      (Nat.add_comm 1 (n + 1)) =
    (Ext.mk₀ φ.τ₃).comp (hT.extClass.comp x (Nat.add_comm 1 (n + 1)))
      (zero_add (n + 2))
  calc
    _ = (hS.extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1)).comp x
        (Nat.add_comm 1 (n + 1)) :=
      (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm
    _ = ((Ext.mk₀ φ.τ₃).comp hT.extClass (zero_add 1)).comp x
        (Nat.add_comm 1 (n + 1)) := by rw [ShortComplex.ShortExact.extClass_naturality hS hT φ]
    _ = _ := Ext.comp_assoc _ _ _ (zero_add 1) (Nat.add_comm 1 (n + 1))
      (by simpa only [zero_add] using Nat.add_comm 1 (n + 1))

/-- Positive Yoneda composition reflects zero, rather than assuming nonzero products. -/
@[simp]
theorem yoneda_comp_eq_zero_iff {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) (x : Ext S.X₁ Y (n + 1)) :
    hS.extClass.comp x (Nat.add_comm 1 (n + 1)) = 0 ↔ x = 0 :=
  (yonedaDimensionShiftEquiv hS Y n).map_eq_zero_iff

end CategoryTheory.Abelian.Ext
