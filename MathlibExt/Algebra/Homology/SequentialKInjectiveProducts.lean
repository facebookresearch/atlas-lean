/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitSingle
public import MathlibExt.Algebra.Homology.SequentialMilnor
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual countable product-cone models of K-injective complexes

Native homotopies to zero of maps into each K-injective factor assemble through
the original degree-evaluation product charts. Their actual coordinate formulas
prove the native homotopy equations, and hence K-injectivity of the chosen
countable cochain product.

The native triangulated right orthogonal to acyclic complexes is closed under
the actual mapping-cone triangle and under shift. Thus the original product
difference cone shifted by minus one is K-injective. Native product and
biproduct injectivity, through the same original degree charts, give termwise
injectivity when it is earned at every factor degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialKInjectiveProducts

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℕᵒᵖ ⥤ CochainComplex C ℤ)

section Homotopies

variable [∀ n : ℕ, (K.obj (op n)).IsKInjective]
  {L : CochainComplex C ℤ} (f : L ⟶ sequentialProduct K) (hL : L.Acyclic)

def coordinateHomotopy (n : ℕ) : Homotopy (f ≫ Pi.π (fun n : ℕ => K.obj (op n)) n) 0 :=
  CochainComplex.IsKInjective.homotopyZero _ hL

/-- Actual native product coordinates of the chosen homotopy family. -/
def component (i j : ℤ) : L.X i ⟶ (sequentialProduct K).X j :=
  Pi.lift (fun n : ℕ => (coordinateHomotopy K f hL n).hom i j) ≫ (sequentialProductEvalIso K j).inv

@[reassoc]
theorem component_projection (i j : ℤ) (n : ℕ) :
    component K f hL i j ≫ (Pi.π (fun n : ℕ => K.obj (op n)) n).f j =
      (coordinateHomotopy K f hL n).hom i j := by
  rw [← sequentialProductEvalIso_hom_π K j n]
  simp only [component, Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π]

/-- Native projection tests prove the actual product homotopy, with no assumed
product homotopy equivalence or acyclicity of the target. -/
def productHomotopy : Homotopy f 0 where
  hom := component K f hL
  zero i j hij := by
    apply (cancel_mono (sequentialProductEvalIso K j).hom).1
    apply Pi.hom_ext
    intro n
    simpa only [Category.assoc, sequentialProductEvalIso_hom_π, component_projection,
      CategoryTheory.Limits.zero_comp] using (coordinateHomotopy K f hL n).zero i j hij
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by change i - 1 + 1 = i; omega)]
    apply (cancel_mono (sequentialProductEvalIso K i).hom).1
    apply Pi.hom_ext
    intro n
    simp only [Preadditive.add_comp, Category.assoc, sequentialProductEvalIso_hom_π,
      HomologicalComplex.zero_f, CategoryTheory.Limits.zero_comp, add_zero,
      component_projection]
    rw [← (Pi.π (fun n : ℕ => K.obj (op n)) n).comm (i - 1) i]
    simp only [component_projection_assoc, component_projection, Category.assoc]
    have hc := (coordinateHomotopy K f hL n).comm i
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by change i - 1 + 1 = i; omega)] at hc
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, add_zero] using hc

instance product_isKInjective : (sequentialProduct K).IsKInjective where
  nonempty_homotopy_zero f hL := ⟨productHomotopy K f hL⟩

end Homotopies

/-- The actual native mapping cone of a map of K-injectives is K-injective,
by native distinguished-triangle closure of the acyclic right orthogonal. -/
theorem cone_isKInjective {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    [X.IsKInjective] [Y.IsKInjective] : (mappingCone f).IsKInjective := by
  rw [CochainComplex.isKInjective_iff_rightOrthogonal]
  exact (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal.ext_of_isTriangulatedClosed₃
    (mappingCone.triangleh f) (HomotopyCategory.mappingCone_triangleh_distinguished f)
    (CochainComplex.IsKInjective.rightOrthogonal X) (CochainComplex.IsKInjective.rightOrthogonal Y)

/-- The original native product-difference holim is therefore K-injective. -/
theorem holim_isKInjective [∀ n : ℕ, (K.obj (op n)).IsKInjective] :
    (sequentialHomotopyLimit K).IsKInjective := by
  haveI := product_isKInjective K
  haveI := cone_isKInjective (sequentialDifference K)
  change ((mappingCone (sequentialDifference K))⟦(-1 : ℤ)⟧).IsKInjective
  infer_instance

/-- Native product injectivity gives the actual chosen product degree. -/
theorem product_degree_injective (i : ℤ) [∀ n : ℕ, Injective ((K.obj (op n)).X i)] :
    Injective ((sequentialProduct K).X i) :=
  (CategoryTheory.Injective.iso_iff (sequentialProductEvalIso K i)).mpr inferInstance

/-- Native product and biproduct injectivity give the original adjacent-degree
shifted-cone coefficient object. -/
theorem holim_degree_injective (i : ℤ) [∀ (n : ℕ) (j : ℤ), Injective ((K.obj (op n)).X j)] :
    Injective ((sequentialHomotopyLimit K).X i) := by
  haveI := product_degree_injective K i
  haveI := product_degree_injective K (i - 1)
  exact (CategoryTheory.Injective.iso_iff (sequentialHomotopyLimitXIso K i)).mpr inferInstance

end CochainComplex.SequentialKInjectiveProducts
