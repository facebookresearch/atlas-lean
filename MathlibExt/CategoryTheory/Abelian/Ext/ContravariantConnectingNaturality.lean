/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Naturality and dimension shifting for the standard Ext connecting map

The contravariant connecting map in degree n is multiplication by the
extension class, with the sign (-1)^(n+1). Maps of short exact sequences
and coefficient maps commute with that signed map. When the middle
object is projective, the connecting map is bijective in positive
degrees and gives the dimension-shift isomorphism. The isomorphism
retains the standard connecting map as its forward map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact)
  (φ : S' ⟶ S) {Y Y' : C} (g : Y ⟶ Y') (n : ℕ)

private theorem connectingYoneda_source (e : Ext S.X₁ Y n) :
    hS'.extClass.comp ((mk₀ φ.τ₁).comp e (zero_add n)) (Nat.add_comm 1 n) =
      (mk₀ φ.τ₃).comp (hS.extClass.comp e (Nat.add_comm 1 n)) (zero_add (n + 1)) := by
  have hn := hS'.extClass_naturality hS φ
  calc
    _ = (hS'.extClass.comp (mk₀ φ.τ₁) (add_zero 1)).comp e (Nat.add_comm 1 n) :=
      (comp_assoc_of_second_deg_zero hS'.extClass (mk₀ φ.τ₁) e (Nat.add_comm 1 n)).symm
    _ = ((mk₀ φ.τ₃).comp hS.extClass (zero_add 1)).comp e (Nat.add_comm 1 n) :=
      congrArg (fun x => x.comp e (Nat.add_comm 1 n)) hn
    _ = _ := comp_assoc (mk₀ φ.τ₃) hS.extClass e (zero_add 1)
      (Nat.add_comm 1 n) (by omega)

/-- The standard contravariant connecting map is natural in a map of short
exact sequences and in an arbitrary coefficient map, in every degree. -/
theorem δ_naturality (e : Ext S.X₁ Y n) :
    Ext.δ hS' n (n + 1) rfl
        (((mk₀ φ.τ₁).comp e (zero_add n)).comp (mk₀ g) (add_zero n)) =
      ((mk₀ φ.τ₃).comp (Ext.δ hS n (n + 1) rfl e) (zero_add (n + 1))).comp
        (mk₀ g) (add_zero (n + 1)) := by
  have h : hS'.extClass.comp
      (((mk₀ φ.τ₁).comp e (zero_add n)).comp (mk₀ g) (add_zero n))
      (Nat.add_comm 1 n) =
    ((mk₀ φ.τ₃).comp (hS.extClass.comp e (Nat.add_comm 1 n))
      (zero_add (n + 1))).comp (mk₀ g) (add_zero (n + 1)) := by
    rw [← comp_assoc_of_third_deg_zero, connectingYoneda_source]
  simpa [Ext.δ_apply, Units.smul_def] using
    congrArg (fun x => Int.negOnePow (n + 1) • x) h

section DimensionShift

/-- For a projective middle object, the standard connecting map is
surjective without a restriction on the coefficient. -/
theorem δ_surjective_of_projective_middle (Y : C) [Projective S.X₂] (n : ℕ) :
    Function.Surjective (Ext.δ (Y := Y) hS n (n + 1) rfl) := by
  intro e
  exact Ext.δ_exact₃ hS e
    (Ext.eq_zero_of_projective ((mk₀ S.g).comp e (zero_add (n + 1)))) rfl

/-- In positive degree, projectivity of the middle object also makes the
standard connecting map injective. -/
theorem δ_injective_of_projective_middle (Y : C) [Projective S.X₂]
    (n : ℕ) (hn : 0 < n) :
    Function.Injective (Ext.δ (Y := Y) hS n (n + 1) rfl) := by
  cases n with
  | zero => omega
  | succ k =>
    intro e e' h
    have hz : Ext.δ hS (k + 1) (k + 2) rfl (e - e') = 0 := by
      rw [map_sub, h, sub_self]
    obtain ⟨p, hp⟩ := Ext.δ_exact₁ hS (e - e') rfl hz
    have hp0 : p = 0 := Ext.eq_zero_of_projective p
    rw [hp0, comp_zero] at hp
    exact sub_eq_zero.mp hp.symm

/-- A projective middle object gives a positive-degree dimension-shift
isomorphism whose forward map is the standard connecting map. -/
def standardDimensionShiftIso (Y : C) [Projective S.X₂] (n : ℕ) (hn : 0 < n) :
    AddCommGrpCat.of (Ext.{w} S.X₁ Y n) ≅
      AddCommGrpCat.of (Ext.{w} S.X₃ Y (n + 1)) :=
  (AddEquiv.ofBijective (Ext.δ (Y := Y) hS n (n + 1) rfl)
    ⟨δ_injective_of_projective_middle hS Y n hn,
      δ_surjective_of_projective_middle hS Y n⟩).toAddCommGrpIso

/-- The dimension-shift isomorphism keeps the standard signed connecting
map on every representative. -/
@[simp]
theorem standardDimensionShiftIso_hom_apply (Y : C) [Projective S.X₂]
    (n : ℕ) (hn : 0 < n) (e : Ext S.X₁ Y n) :
    (standardDimensionShiftIso hS Y n hn).hom.hom e = Ext.δ hS n (n + 1) rfl e := rfl

/-- Source and coefficient maps commute with positive-degree dimension
shifting through the standard signed connecting map. -/
@[reassoc]
theorem standardDimensionShiftIso_naturality [Projective S.X₂] [Projective S'.X₂]
    (g : Y ⟶ Y') (n : ℕ) (hn : 0 < n) :
    ((extFunctor n).map φ.τ₁.op).app Y ≫ (extFunctorObj S'.X₁ n).map g ≫
        (standardDimensionShiftIso hS' Y' n hn).hom =
      (standardDimensionShiftIso hS Y n hn).hom ≫
        ((extFunctor (n + 1)).map φ.τ₃.op).app Y ≫
        (extFunctorObj S'.X₃ (n + 1)).map g := by
  apply AddCommGrpCat.ext
  intro e
  exact δ_naturality hS hS' φ g n e

/-- The inverse dimension-shift reader respects the same source and
coefficient maps. This gives the backward computing square directly. -/
@[reassoc]
theorem standardDimensionShiftIso_inverse_naturality [Projective S.X₂] [Projective S'.X₂]
    (g : Y ⟶ Y') (n : ℕ) (hn : 0 < n) :
    ((extFunctor (n + 1)).map φ.τ₃.op).app Y ≫
        (extFunctorObj S'.X₃ (n + 1)).map g ≫
        (standardDimensionShiftIso hS' Y' n hn).inv =
      (standardDimensionShiftIso hS Y n hn).inv ≫
        ((extFunctor n).map φ.τ₁.op).app Y ≫ (extFunctorObj S'.X₁ n).map g := by
  apply (cancel_epi (standardDimensionShiftIso hS Y n hn).hom).1
  have h := standardDimensionShiftIso_naturality hS hS' φ g n hn
  have hc := congrArg (fun f => f ≫ (standardDimensionShiftIso hS' Y' n hn).inv) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using hc.symm

end DimensionShift

section TwoStep

variable (e : S'.X₃ ≅ S.X₁) (Y) (n)

private theorem twoStepYoneda (x : Ext S'.X₁ Y n) :
    hS.extClass.comp
      ((mk₀ e.inv).comp (hS'.extClass.comp x (Nat.add_comm 1 n))
        (zero_add (n + 1))) (Nat.add_comm 1 (n + 1)) =
    ((hS.extClass.comp (mk₀ e.inv) (add_zero 1)).comp hS'.extClass rfl).comp x
      (Nat.add_comm 2 n) := by
  rw [← comp_assoc_of_second_deg_zero]
  exact (comp_assoc (hS.extClass.comp (mk₀ e.inv) (add_zero 1)) hS'.extClass x
    rfl (Nat.add_comm 1 n) (by omega)).symm

/-- Two successive standard connecting maps compose to the spliced Yoneda
product with both of their standard degree signs. The intervening isomorphism
identifies the source of the second resolution step with the first kernel. -/
theorem δ_twoStep (x : Ext S'.X₁ Y n) :
    Ext.δ hS (n + 1) (n + 2) rfl
      ((mk₀ e.inv).comp (Ext.δ hS' n (n + 1) rfl x) (zero_add (n + 1))) =
    (Int.negOnePow (n + 2) * Int.negOnePow (n + 1)) •
      (((hS.extClass.comp (mk₀ e.inv) (add_zero 1)).comp hS'.extClass rfl).comp x
        (Nat.add_comm 2 n)) := by
  simpa [Ext.δ_apply, Units.smul_def, smul_smul] using
    congrArg (fun x => (Int.negOnePow (n + 2) * Int.negOnePow (n + 1)) • x)
      (twoStepYoneda hS hS' e Y n x)

/-- Two positive-degree dimension shifts compose using their standard
connecting maps and the actual middle source isomorphism. -/
def standardTwoStepDimensionShiftIso [Projective S.X₂] [Projective S'.X₂]
    (hn : 0 < n) :
    AddCommGrpCat.of (Ext.{w} S'.X₁ Y n) ≅
      AddCommGrpCat.of (Ext.{w} S.X₃ Y (n + 2)) :=
  standardDimensionShiftIso hS' Y n hn ≪≫
    ((extFunctor (n + 1)).mapIso e.op.symm).app Y ≪≫
    standardDimensionShiftIso hS Y (n + 1) (Nat.zero_lt_succ n)

/-- The two-step isomorphism is evaluated by the two standard connecting
maps, with source transport in between. -/
@[simp]
theorem standardTwoStepDimensionShiftIso_apply [Projective S.X₂] [Projective S'.X₂]
    (hn : 0 < n) (x : Ext S'.X₁ Y n) :
    (standardTwoStepDimensionShiftIso hS hS' e Y n hn).hom.hom x =
      Ext.δ hS (n + 1) (n + 2) rfl
        ((mk₀ e.inv).comp (Ext.δ hS' n (n + 1) rfl x) (zero_add (n + 1))) := rfl

end TwoStep

end CategoryTheory.Abelian.Ext
