/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.GradedObject.SingleZeroMonoidal
public import MathlibExt.Algebra.Homology.GradedHomology.ZeroDifferential
public import MathlibExt.Algebra.Homology.ChainComplex.KoszulBraidingCategory
public import MathlibExt.Algebra.Homology.HomologyCoalgebra.ProjectiveFlatKunneth

/-!
# Canonical monoidal reception in chain degree zero

The existing graded reconstruction receives the native degree-zero
graded functor. Its strong monoidal data come from the existing degree
equivalence. The actual forgetful tensor map is identity, and the
existing signed interchange proves braided compatibility.

Projective coefficient modules give projective terms in this actual
chain object. Its structural zero differentials and native homology
comparison then prove flat homology, without a Künneth hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul CategoryTheory.GradedObject.SingleZero
open scoped HomologicalComplex.Koszul

universe u v

namespace HomologicalComplex.DegreeZero

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ
local notation "Gr" => GradedObject ℕ MC
local notation "c" => ComplexShape.down ℕ
local notation "Z" => zeroDifferentialFunctor (C := MC) c

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

/-- Reuse the existing strong reconstruction and the native monoidal subcategory inclusion. -/
def zeroDifferentialMonoidal : Z.Monoidal := by
  change (ZeroDifferential.fromGraded MC c ⋙ (ZeroDifferential.objects MC c).ι).Monoidal
  infer_instance

local instance : Z.Monoidal := zeroDifferentialMonoidal

/-- The canonical reconstruction comparison is identity on the actual degree objects. -/
theorem forget_μ_zeroDifferential (X Y : Gr) :
    (forget MC c).map (μ Z X Y) = 𝟙 (X ⊗ Y) := by
  let e := ZeroDifferential.gradedEquivalence MC c
  letI : e.inverse.Monoidal := ZeroDifferential.degrees_monoidal
  letI : e.functor.Monoidal := ZeroDifferential.fromGraded_monoidal
  letI : e.symm.IsMonoidal := by infer_instance
  have h : μ (e.functor ⋙ e.inverse) X Y ≫ e.unitIso.inv.app (X ⊗ Y) =
      (e.unitIso.inv.app X ⊗ₘ e.unitIso.inv.app Y) ≫ μ (𝟭 Gr) X Y :=
    NatTrans.IsMonoidal.tensor X Y
  change 𝟙 (X ⊗ Y) ≫ (forget MC c).map (μ Z X Y) ≫ 𝟙 (X ⊗ Y) =
    (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) at h
  simpa only [Category.id_comp, Category.comp_id, id_tensorHom_id] using h

/-- Canonical reconstruction respects the already defined signed chain interchange. -/
def zeroDifferentialLaxBraided : Z.LaxBraided where
  toLaxMonoidal := zeroDifferentialMonoidal.toLaxMonoidal
  braided X Y := by
    apply (forget MC c).map_injective
    rw [Functor.map_comp, Functor.map_comp, forget_μ_zeroDifferential,
      forget_μ_zeroDifferential, Category.id_comp, Category.comp_id]
    change (GradedHomology.koszulSwap X Y).hom =
      (forget MC c).map (koszulTensorBraidingIso (Z.obj X) (Z.obj Y)).hom
    exact (Koszul.forget_map_koszul (Z.obj X) (Z.obj Y)).symm

local instance : Z.LaxBraided := zeroDifferentialLaxBraided

/-- Place coefficients in chain degree zero using only the native graded and complex functors. -/
def functor : MC ⥤ Ch := GradedObject.single₀ ℕ ⋙ Z

/-- The canonical degree-zero reception functor is strong monoidal. -/
instance functor_monoidal : (functor (R := R)).Monoidal := by
  unfold functor
  infer_instance

/-- Its tensor comparisons preserve the canonical Koszul braidings. -/
instance functor_laxBraided : (functor (R := R)).LaxBraided := by
  unfold functor
  infer_instance

/-- The actual degree objects are the native single-degree objects. -/
@[simp] theorem functor_obj_X (M : MC) (n : ℕ) :
    ((functor (R := R)).obj M).X n = (GradedObject.single₀ ℕ).obj M n := rfl

/-- Degree maps retain the actual native single-degree maps. -/
@[simp] theorem functor_map_f {M N : MC} (f : M ⟶ N) (n : ℕ) :
    ((functor (R := R)).map f).f n = (GradedObject.single₀ ℕ).map f n := rfl

/-- The actual chain comparison retains the proved native single-degree tensor comparison. -/
theorem functor_μ_f (M N : MC) (n : ℕ) :
    (μ (functor (R := R)) M N).f n =
      GradedObject.SingleZero.tensorComparisonHom M N n := by
  change (μ Z ((GradedObject.single₀ ℕ).obj M) ((GradedObject.single₀ ℕ).obj N)).f n ≫
      GradedObject.SingleZero.tensorComparisonHom M N n = _
  have h := congrArg (fun f => f n)
    (forget_μ_zeroDifferential ((GradedObject.single₀ ℕ).obj M)
      ((GradedObject.single₀ ℕ).obj N))
  rw [show (μ Z ((GradedObject.single₀ ℕ).obj M) ((GradedObject.single₀ ℕ).obj N)).f n =
    𝟙 _ from h, Category.id_comp]

/-- This actual complex has structural zero differentials. -/
theorem functor_zeroDifferential (M : MC) : ZeroDifferential ((functor (R := R)).obj M) :=
  zeroDifferentialFunctor_obj_d ((GradedObject.single₀ ℕ).obj M)

/-- Projective coefficients give projective actual terms, including the initial positive terms. -/
theorem functor_terms_projective (M : MC) [Projective M] (n : ℕ) :
    Projective (((functor (R := R)).obj M).X n) := by
  by_cases hn : n = 0
  · subst n
    exact inferInstanceAs (Projective M)
  · let h := GradedObject.isInitialSingleObjApply 0 M n hn
    refine ⟨?_⟩
    intro E X f e he
    exact ⟨h.to E, h.hom_ext _ _⟩

/-- Native zero-differential homology and projective terms earn actual coefficient flatness. -/
theorem functor_homology_flat (M : MC) [Projective M] (n : ℕ) :
    Module.Flat R (((functor (R := R)).obj M).homology n) := by
  let K := (functor (R := R)).obj M
  letI : Module.Flat R (K.X n) :=
    HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective K
      (functor_terms_projective M) n
  exact Module.Flat.of_linearEquiv
    (K.zeroDifferentialHomologyIso n (functor_zeroDifferential M)).symm.toLinearEquiv

end HomologicalComplex.DegreeZero
