/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ConnectingYonedaProducts
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Coefficient dimension shifting and the two connecting directions

The coefficient connecting map is right multiplication by the extension
class. If the middle coefficient is injective, this map gives a
positive-degree dimension-shift isomorphism, natural in the source.
Homogeneous source Yoneda actions commute with its forward and inverse maps.

The standard contravariant source connecting map and the coefficient
connecting map anticommute. Consequently the two orders of source and
coefficient dimension shifting differ by a minus sign in every positive
degree. The sign follows from their connecting-map conventions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {T : ShortComplex C} (hT : T.ShortExact) {X Y : C}

/-- An injective middle coefficient makes its coefficient connecting map
surjective in every nonnegative degree. -/
theorem coefficientConnecting_surjective (X : C) [Injective T.X₂] (n : ℕ) :
    Function.Surjective (hT.extClass.postcomp X (show n + 1 = n + 1 by rfl)) := by
  intro e
  exact covariant_sequence_exact₁ X hT e
    (eq_zero_of_injective (e.comp (mk₀ T.f) (add_zero (n + 1)))) rfl

/-- An injective middle coefficient makes its coefficient connecting map
injective in positive degree. -/
theorem coefficientConnecting_injective (X : C) [Injective T.X₂] (n : ℕ) (hn : 0 < n) :
    Function.Injective (hT.extClass.postcomp X (show n + 1 = n + 1 by rfl)) := by
  cases n with
  | zero => omega
  | succ k =>
    intro e e' h
    have hz : (e - e').comp hT.extClass rfl = 0 := by
      change (hT.extClass.postcomp X rfl) (e - e') = 0
      rw [map_sub, h, sub_self]
    obtain ⟨a, ha⟩ := covariant_sequence_exact₃ X hT (e - e') rfl hz
    have ha0 : a = 0 := eq_zero_of_injective a
    rw [ha0, zero_comp] at ha
    exact sub_eq_zero.mp ha.symm

/-- Coefficient dimension shifting uses the unsigned coefficient
connecting map and its bijectivity for an injective middle coefficient. -/
def coefficientDimensionShiftIso (X : C) [Injective T.X₂] (n : ℕ) (hn : 0 < n) :
    AddCommGrpCat.of (Ext.{w} X T.X₃ n) ≅ AddCommGrpCat.of (Ext.{w} X T.X₁ (n + 1)) :=
  (AddEquiv.ofBijective (hT.extClass.postcomp X rfl)
    ⟨coefficientConnecting_injective hT X n hn, coefficientConnecting_surjective hT X n⟩).toAddCommGrpIso

/-- The coefficient dimension shift sends a representative to its right
Yoneda product with the extension class. -/
@[simp]
theorem coefficientDimensionShiftIso_hom_apply (X : C) [Injective T.X₂]
    (n : ℕ) (hn : 0 < n) (a : Ext X T.X₃ n) :
    (coefficientDimensionShiftIso hT X n hn).hom.hom a = a.comp hT.extClass rfl := rfl

/-- Coefficient dimension shifting assembles into a natural isomorphism
of contravariant source functors. -/
def coefficientDimensionShiftNaturalIso [Injective T.X₂] (n : ℕ) (hn : 0 < n) :
    (extFunctor n).flip.obj T.X₃ ≅ (extFunctor (n + 1)).flip.obj T.X₁ :=
  NatIso.ofComponents (fun X => coefficientDimensionShiftIso hT X.unop n hn) (by
    intro X X' f
    exact (yonedaPostcomp hT.extClass rfl).naturality f)

/-- The source-natural isomorphism keeps the homogeneous coefficient action
of the extension class as its forward natural transformation. -/
@[simp]
theorem coefficientDimensionShiftNaturalIso_hom [Injective T.X₂] (n : ℕ) (hn : 0 < n) :
    (coefficientDimensionShiftNaturalIso hT n hn).hom = yonedaPostcomp hT.extClass rfl := by
  apply NatTrans.ext
  intro X
  apply AddCommGrpCat.ext
  intro a
  rfl

/-- Homogeneous source products commute with the coefficient dimension
shift, with no additional sign. -/
@[reassoc]
theorem coefficientDimensionShift_yoneda [Injective T.X₂] {p n : ℕ}
    (hn : 0 < n) (α : Ext X Y p) :
    (yonedaPrecomp α (show p + n = p + n by rfl)).app T.X₃ ≫
        (coefficientDimensionShiftIso hT X (p + n) (by omega)).hom =
      (coefficientDimensionShiftIso hT Y n hn).hom ≫
        (yonedaPrecomp α (show p + (n + 1) = p + n + 1 by omega)).app T.X₁ := by
  apply AddCommGrpCat.ext
  intro β
  exact comp_assoc α β hT.extClass rfl rfl rfl

/-- The inverse coefficient reader respects the same homogeneous source
actions. -/
@[reassoc]
theorem coefficientDimensionShift_inverse_yoneda [Injective T.X₂] {p n : ℕ}
    (hn : 0 < n) (α : Ext X Y p) :
    (yonedaPrecomp α (show p + (n + 1) = p + n + 1 by omega)).app T.X₁ ≫
        (coefficientDimensionShiftIso hT X (p + n) (by omega)).inv =
      (coefficientDimensionShiftIso hT Y n hn).inv ≫
        (yonedaPrecomp α (show p + n = p + n by rfl)).app T.X₃ := by
  apply (cancel_epi (coefficientDimensionShiftIso hT Y n hn).hom).1
  have h := coefficientDimensionShift_yoneda hT hn α
  have hc := congrArg (fun f => f ≫ (coefficientDimensionShiftIso hT X (p + n) (by omega)).inv) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using hc.symm

section BothDirections

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- Source and coefficient connecting maps anticommute, using the standard
contravariant sign and the unsigned coefficient connecting map. -/
theorem δ_coefficient_anticommute {n : ℕ} (a : Ext S.X₁ T.X₃ n) :
    Ext.δ hS (n + 1) (n + 2) rfl (a.comp hT.extClass rfl) =
      -((Ext.δ hS n (n + 1) rfl a).comp hT.extClass rfl) := by
  simpa only [Int.negOnePow_one, Units.neg_smul, one_smul] using
    δ_comp_yoneda hS a hT.extClass

/-- The two orders of source and coefficient dimension shifting differ by
a minus sign. Both isomorphisms are obtained from their connecting maps. -/
@[reassoc]
theorem sourceCoefficientDimensionShift_anticommute [Projective S.X₂] [Injective T.X₂]
    (n : ℕ) (hn : 0 < n) :
    (standardDimensionShiftIso hS T.X₃ n hn).hom ≫
        (coefficientDimensionShiftIso hT S.X₃ (n + 1) (by omega)).hom =
      -((coefficientDimensionShiftIso hT S.X₁ n hn).hom ≫
        (standardDimensionShiftIso hS T.X₁ (n + 1) (by omega)).hom) := by
  apply AddCommGrpCat.ext
  intro a
  simpa only [neg_neg] using
    (congrArg (fun x => -x) (δ_coefficient_anticommute hT hS a)).symm

end BothDirections

end CategoryTheory.Abelian.Ext
