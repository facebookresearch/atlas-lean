/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.Single
meta import Lean.Elab.Tactic.Omega

/-!
# Homogeneous cochains from an original single complex

A cochain from an object placed in degree zero is exactly a morphism from
that object to the target term. Its inverse is the existing native
`Cochain.single` constructor. No target support or cocycle hypothesis is
needed, and the degree is an arbitrary integer.

The differential and postcomposition formulas use the original target
differential and component maps. The equivalence is linear whenever the
ambient category is linear; its additive form needs only a zero object.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- Cochains from the native single object in degree zero are the morphisms
to the target term. The inverse uses the original native single cochain. -/
def singleSourceHomAddEquiv (U : C) (A : CochainComplex C ℤ) (n : ℤ) :
    Cochain ((HomologicalComplex.single C (.up ℤ) 0).obj U) A n ≃+ (U ⟶ A.X n) where
  toFun z := (singleObjXSelf (.up ℤ) 0 U).inv ≫ z.v 0 n (zero_add n)
  invFun f := single ((singleObjXSelf (.up ℤ) 0 U).hom ≫ f) n
  left_inv z := by
    apply Cochain.ext
    intro i j hij
    by_cases hi : i = 0
    · subst i
      have hj : j = n := by omega
      subst j
      simp only [single_v, Category.assoc, Iso.hom_inv_id_assoc]
    · exact (isZero_single_obj_X (.up ℤ) 0 U i hi).eq_of_src _ _
  right_inv f := by
    simp only [single_v, Category.assoc, Iso.inv_hom_id_assoc]
  map_add' z z' := by
    simp only [add_v, Preadditive.comp_add]

/-- The forward coordinate is the original degree-zero source chart
followed by the original homogeneous component. -/
theorem singleSourceHomAddEquiv_apply (U : C) (A : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain ((HomologicalComplex.single C (.up ℤ) 0).obj U) A n) :
    singleSourceHomAddEquiv U A n z =
      (singleObjXSelf (.up ℤ) 0 U).inv ≫ z.v 0 n (zero_add n) := rfl

/-- The inverse coordinate is the existing single cochain of the original
map to the target term, transported by the native source chart. -/
theorem singleSourceHomAddEquiv_symm_apply
    (U : C) (A : CochainComplex C ℤ) (n : ℤ) (f : U ⟶ A.X n) :
    (singleSourceHomAddEquiv U A n).symm f =
      single ((singleObjXSelf (.up ℤ) 0 U).hom ≫ f) n := rfl

/-- The homogeneous differential is the original target differential in
these coordinates. The original single source has zero differential. -/
theorem singleSourceHomAddEquiv_δ (U : C) (A : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain ((HomologicalComplex.single C (.up ℤ) 0).obj U) A n) :
    singleSourceHomAddEquiv U A (n + 1) (HomComplex.δ n (n + 1) z) =
      singleSourceHomAddEquiv U A n z ≫ A.d n (n + 1) := by
  change (singleObjXSelf (.up ℤ) 0 U).inv ≫
      (HomComplex.δ n (n + 1) z).v 0 (n + 1) (zero_add _) =
    ((singleObjXSelf (.up ℤ) 0 U).inv ≫ z.v 0 n (zero_add n)) ≫ A.d n (n + 1)
  rw [HomComplex.δ_v n (n + 1) rfl z 0 (n + 1) (zero_add _) n 1 (by omega) rfl]
  simp only [single_obj_d, zero_comp, smul_zero, add_zero, Category.assoc]

/-- A target complex morphism acts by its original component map on the
single-source coordinate. No invertibility is required. -/
theorem singleSourceHomAddEquiv_comp_ofHom (U : C)
    {A B : CochainComplex C ℤ} (φ : A ⟶ B) (n : ℤ)
    (z : Cochain ((HomologicalComplex.single C (.up ℤ) 0).obj U) A n) :
    singleSourceHomAddEquiv U B n (z.comp (ofHom φ) (add_zero n)) =
      singleSourceHomAddEquiv U A n z ≫ φ.f n := by
  change (singleObjXSelf (.up ℤ) 0 U).inv ≫
      (z.comp (ofHom φ) (add_zero n)).v 0 n (zero_add n) =
    ((singleObjXSelf (.up ℤ) 0 U).inv ≫ z.v 0 n (zero_add n)) ≫ φ.f n
  rw [comp_zero_cochain_v, ofHom_v]
  simp only [Category.assoc]

/-- A map of the original degree-zero source objects acts by its original
precomposition on the single-source coordinate. -/
theorem singleSourceHomAddEquiv_ofHom_comp {U V : C} (u : V ⟶ U)
    (A : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain ((HomologicalComplex.single C (.up ℤ) 0).obj U) A n) :
    singleSourceHomAddEquiv V A n
        ((ofHom ((HomologicalComplex.single C (.up ℤ) 0).map u)).comp z (zero_add n)) =
      u ≫ singleSourceHomAddEquiv U A n z := by
  change (singleObjXSelf (.up ℤ) 0 V).inv ≫
      ((ofHom ((HomologicalComplex.single C (.up ℤ) 0).map u)).comp z (zero_add n)).v
        0 n (zero_add n) =
    u ≫ ((singleObjXSelf (.up ℤ) 0 U).inv ≫ z.v 0 n (zero_add n))
  rw [zero_cochain_comp_v, ofHom_v, single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The same native single-source coordinates form a linear equivalence
for any ring of scalars over which the ambient category is linear. -/
def singleSourceHomLinearEquiv (S : Type w) [Ring S] [Linear S C]
    (U : C) (A : CochainComplex C ℤ) (n : ℤ) :
    Cochain ((HomologicalComplex.single C (.up ℤ) 0).obj U) A n ≃ₗ[S] (U ⟶ A.X n) :=
  { singleSourceHomAddEquiv U A n with
    map_smul' r z := by
      change (singleObjXSelf (.up ℤ) 0 U).inv ≫ (r • z).v 0 n (zero_add n) =
        r • ((singleObjXSelf (.up ℤ) 0 U).inv ≫ z.v 0 n (zero_add n))
      rw [smul_v, Linear.comp_smul] }

/-- The linear equivalence retains the exact additive coordinate function. -/
theorem singleSourceHomLinearEquiv_apply (S : Type w) [Ring S] [Linear S C]
    (U : C) (A : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain ((HomologicalComplex.single C (.up ℤ) 0).obj U) A n) :
    singleSourceHomLinearEquiv S U A n z = singleSourceHomAddEquiv U A n z := rfl

end CochainComplex.HomComplex.Cochain
