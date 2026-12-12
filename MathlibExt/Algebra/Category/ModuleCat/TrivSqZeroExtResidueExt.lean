/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.TrivSqZeroExtResidueHomComplex
public import MathlibExt.Algebra.Category.ModuleCat.TrivSqZeroExtPeriodicScalarMaps
public import MathlibExt.CategoryTheory.Abelian.Projective.ExtDegreeZero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Native Ext from the dual-number residue over a commutative ring

The native periodic projective resolution gives actual Ext cocycles from
regular-module maps to a quotient-restricted coefficient module. Every
such map kills epsilon precomposition, and every possible coboundary
vanishes. Evaluation at the lifted unit therefore identifies native Ext
with the original coefficient module in every nonnegative degree.

The forward class constructor is native `ProjectiveResolution.extMk`.
Its bijectivity follows from native cocycle surjectivity and the proved
zero-class criteria. Coefficient naturality is the native postcomposition
law. The original wide coefficient module is retained; only the residue
source and its regular projective resolution use native universe lift.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe w u v

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k]

local notation "C" => ModuleCat.{max u v} (TrivSqZeroExt k k)
local notation "P" => projectiveResolutionULift.{u, v} k

/-- The actual source scalar map is read at the same lifted regular generator. -/
theorem regularHomEquiv_sourceScalar (V : ModuleCat.{max u v} k) (c : k)
    (f : regularULift.{u, v} k ⟶ (residueFunctor k).obj V) :
    regularHomEquiv k V (scalarRegularMapULift.{u, v} k c ≫ f) =
      c • regularHomEquiv k V f := by
  change f (scalarRegularMapULift.{u, v} k c (ULift.up 1)) = c • (f (ULift.up 1) : V)
  rw [scalarRegularMapULift_apply_one]
  have h := f.hom.map_smul (algebraMap k (TrivSqZeroExt k k) c) (ULift.up 1)
  rw [regularULift_smul, mul_one, residueFunctor_smul] at h
  simpa only [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl] using h

section ExtUniverse

variable [HasExt.{w} C]

/-- An original coefficient vector defines an actual native Ext cocycle in every degree. -/
def residueValueClass.{w, u, v} (V : ModuleCat.{max u v} k) (n : ℕ) (x : V) :
    Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n :=
  P.extMk (n := n) ((regularHomEquiv k V).symm x) (n + 1) rfl (by
    rw [projectiveResolutionULift_d]
    exact differential_precompose_zero k V _)

/-- The class of a given term map is the class of its actual evaluation at the lifted unit. -/
theorem residueValueClass_regularHom (V : ModuleCat.{max u v} k) (n : ℕ)
    (f : regularULift.{u, v} k ⟶ (residueFunctor k).obj V) :
    residueValueClass k V n (regularHomEquiv k V f) =
      P.extMk (n := n) f (n + 1) rfl (by
        rw [projectiveResolutionULift_d]
        exact differential_precompose_zero k V f) := by
  dsimp only [residueValueClass]
  rw [LinearEquiv.symm_apply_apply]

theorem residueValueClass_add (V : ModuleCat.{max u v} k) (n : ℕ) (x y : V) :
    residueValueClass k V n (x + y) = residueValueClass k V n x + residueValueClass k V n y := by
  dsimp only [residueValueClass]
  rw [(regularHomEquiv k V).symm.map_add]
  exact (P.add_extMk (n := n) _ _ (n + 1) rfl _ _).symm

theorem residueValueClass_smul (V : ModuleCat.{max u v} k) (n : ℕ) (a : k) (x : V) :
    residueValueClass k V n (a • x) = a • residueValueClass k V n x := by
  dsimp only [residueValueClass]
  rw [(regularHomEquiv k V).symm.map_smul]
  exact (P.smul_extMk (n := n) a _ (n + 1) rfl _).symm

/-- The same native class constructor, bundled with its proved k-linearity. -/
def residueValueClassLinearMap.{w, u, v} (V : ModuleCat.{max u v} k) (n : ℕ) :
    V →ₗ[k] Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n where
  toFun := residueValueClass k V n
  map_add' := residueValueClass_add k V n
  map_smul' := residueValueClass_smul k V n

/-- Zero classes have zero coefficient values, including the genuine degree-zero branch. -/
theorem residueValueClass_eq_zero_iff (V : ModuleCat.{max u v} k) (n : ℕ) (x : V) :
    residueValueClass k V n x = 0 ↔ x = 0 := by
  cases n with
  | zero =>
      change P.extMk (n := 0) ((regularHomEquiv k V).symm x) 1 rfl _ = 0 ↔ x = 0
      rw [P.extMk_eq_zero_iff_degree_zero]
      constructor
      · intro h
        apply (regularHomEquiv k V).symm.injective
        simpa only [map_zero] using h
      · rintro rfl
        exact map_zero _
  | succ n =>
      let f := (regularHomEquiv k V).symm x
      have hf : P.complex.d (n + 1 + 1) (n + 1) ≫ f = 0 := by
        rw [projectiveResolutionULift_d]
        exact differential_precompose_zero k V f
      change P.extMk (n := n + 1) f (n + 1 + 1) rfl hf = 0 ↔ x = 0
      rw [P.extMk_eq_zero_iff (n := n + 1) f (n + 1 + 1) rfl hf n rfl]
      constructor
      · rintro ⟨g, hg⟩
        have hg0 : P.complex.d (n + 1) n ≫ g = 0 := by
          rw [projectiveResolutionULift_d]
          exact differential_precompose_zero k V g
        have hf0 : f = 0 := by rw [← hg, hg0]
        have hx := congrArg (regularHomEquiv k V) hf0
        simpa only [f, LinearEquiv.apply_symm_apply, map_zero] using hx
      · rintro rfl
        refine ⟨0, ?_⟩
        simp only [comp_zero, f, map_zero]

theorem residueValueClass_surjective (V : ModuleCat.{max u v} k) (n : ℕ) :
    Function.Surjective (residueValueClass.{w} k V n) := by
  intro α
  obtain ⟨f, hf, hα⟩ := P.extMk_surjective (n := n) α (n + 1) rfl
  refine ⟨regularHomEquiv k V f, ?_⟩
  rw [residueValueClass_regularHom]
  exact hα

theorem residueValueClass_injective (V : ModuleCat.{max u v} k) (n : ℕ) :
    Function.Injective (residueValueClass.{w} k V n) := by
  intro x y h
  have hz : residueValueClass k V n (x - y) = 0 := by
    change (residueValueClassLinearMap k V n) (x - y) = 0
    rw [map_sub]
    change residueValueClass k V n x - residueValueClass k V n y = 0
    rw [h, sub_self]
  exact sub_eq_zero.mp ((residueValueClass_eq_zero_iff k V n (x - y)).1 hz)

/-- Genuine native Ext is computed by the original coefficient vector in every degree. -/
def residueExtEquivOfHasExt.{w, u, v} (V : ModuleCat.{max u v} k) (n : ℕ) :
    Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n ≃ₗ[k] V :=
  (LinearEquiv.ofBijective (residueValueClassLinearMap k V n)
    ⟨residueValueClass_injective k V n, residueValueClass_surjective k V n⟩).symm

@[simp]
theorem residueExtEquivOfHasExt_symm_apply (V : ModuleCat.{max u v} k) (n : ℕ) (x : V) :
    (residueExtEquivOfHasExt.{w} k V n).symm x = residueValueClass k V n x := rfl

@[simp]
theorem residueExtEquivOfHasExt_valueClass (V : ModuleCat.{max u v} k) (n : ℕ) (x : V) :
    residueExtEquivOfHasExt.{w} k V n (residueValueClass k V n x) = x :=
  (residueExtEquivOfHasExt k V n).apply_symm_apply x

/-- The native Ext constructor is read by the actual lifted-unit evaluation. -/
theorem residueExtEquivOfHasExt_extMk (V : ModuleCat.{max u v} k) (n : ℕ)
    (f : regularULift.{u, v} k ⟶ (residueFunctor k).obj V) :
    residueExtEquivOfHasExt.{w} k V n
        (P.extMk (n := n) f (n + 1) rfl (by
          rw [projectiveResolutionULift_d]
          exact differential_precompose_zero k V f)) = regularHomEquiv k V f := by
  rw [← residueValueClass_regularHom, residueExtEquivOfHasExt_valueClass]

/-- Coefficient postcomposition is the native Ext law on the same original vector. -/
theorem residueValueClass_naturality {V W : ModuleCat.{max u v} k} (f : V ⟶ W)
    (n : ℕ) (x : V) :
    (residueValueClass.{w} k V n x).comp
        (Ext.mk₀ ((residueFunctor k).map f)) (add_zero n) =
      residueValueClass k W n (f x) := by
  dsimp only [residueValueClass]
  rw [P.extMk_comp_mk₀]
  congr 1
  apply (regularHomEquiv k W).injective
  rw [regularHomEquiv_naturality]
  simp only [LinearEquiv.apply_symm_apply]

theorem residueExtEquivOfHasExt_naturality {V W : ModuleCat.{max u v} k} (f : V ⟶ W)
    (n : ℕ) (α : Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n) :
    residueExtEquivOfHasExt k W n (α.comp (Ext.mk₀ ((residueFunctor k).map f)) (add_zero n)) =
      f (residueExtEquivOfHasExt k V n α) := by
  obtain ⟨x, rfl⟩ := residueValueClass_surjective k V n α
  rw [residueValueClass_naturality]
  simp only [residueExtEquivOfHasExt_valueClass]

/-- Native source precomposition uses the actual scalar map of the same projective resolution. -/
theorem residueValueClass_sourceScalar (V : ModuleCat.{max u v} k) (c : k) (n : ℕ) (x : V) :
    (Ext.mk₀ (scalarResidueMapULift.{u, v} k c)).comp
        (residueValueClass.{w} k V n x) (zero_add n) = residueValueClass k V n (c • x) := by
  dsimp only [residueValueClass]
  rw [CategoryTheory.ProjectiveResolution.mk₀_comp_extMk (R := P)
    _ (n + 1) rfl _ (scalarResolutionHomULift.{u, v} k c)]
  dsimp only [scalarResolutionHomULift]
  rw [scalarComplexMapULift_f]
  congr 1
  apply (regularHomEquiv k V).injective
  rw [regularHomEquiv_sourceScalar]
  simp only [LinearEquiv.apply_symm_apply]

/-- The original source scalar has its actual coefficient value under the native Ext readout. -/
theorem residueExtEquivOfHasExt_sourceScalar (V : ModuleCat.{max u v} k) (c : k) (n : ℕ)
    (α : Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n) :
    residueExtEquivOfHasExt k V n
        ((Ext.mk₀ (scalarResidueMapULift.{u, v} k c)).comp α (zero_add n)) =
      c • residueExtEquivOfHasExt k V n α := by
  obtain ⟨x, rfl⟩ := residueValueClass_surjective k V n α
  rw [residueValueClass_sourceScalar]
  simp only [residueExtEquivOfHasExt_valueClass]

/-- Source scalar precomposition equals the genuine native k-scalar action on these Ext groups. -/
theorem sourceScalar_comp_eq_smul (V : ModuleCat.{max u v} k) (c : k) (n : ℕ)
    (α : Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n) :
    (Ext.mk₀ (scalarResidueMapULift.{u, v} k c)).comp α (zero_add n) = c • α := by
  apply (residueExtEquivOfHasExt k V n).injective
  rw [residueExtEquivOfHasExt_sourceScalar, map_smul]

/-- The comparison with native homology is earned from the same two explicit readouts. -/
def residueExtHomologyEquiv.{w, u, v} (V : ModuleCat.{max u v} k) (n : ℕ) :
    Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n ≃ₗ[k]
      (homComplex k V).homology n :=
  (residueExtEquivOfHasExt k V n).trans (homComplexHomologyIso k V n).symm.toLinearEquiv

/-- Actual native Ext cocycles map to the original native cycles-quotient classes. -/
theorem residueExtHomologyEquiv_extMk (V : ModuleCat.{max u v} k) (n : ℕ)
    (f : regularULift.{u, v} k ⟶ (residueFunctor k).obj V) :
    residueExtHomologyEquiv.{w} k V n
        (P.extMk (n := n) f (n + 1) rfl (by
          rw [projectiveResolutionULift_d]
          exact differential_precompose_zero k V f)) = homologyClass k V n f := by
  apply (homComplexHomologyIso k V n).toLinearEquiv.injective
  change (homComplexHomologyIso k V n).toLinearEquiv
      ((homComplexHomologyIso k V n).toLinearEquiv.symm
        (residueExtEquivOfHasExt k V n _)) =
    (homComplexHomologyIso k V n).hom (homologyClass k V n f)
  rw [LinearEquiv.apply_symm_apply, homologyClass_readout, residueExtEquivOfHasExt_extMk]

/-- The actual homology chart reads the same native Ext coefficient value. -/
@[simp]
theorem residueExtHomologyEquiv_readout (V : ModuleCat.{max u v} k) (n : ℕ)
    (α : Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n) :
    (homComplexHomologyIso k V n).hom (residueExtHomologyEquiv k V n α) =
      residueExtEquivOfHasExt k V n α := by
  change (homComplexHomologyIso k V n).toLinearEquiv
    ((homComplexHomologyIso k V n).toLinearEquiv.symm
      (residueExtEquivOfHasExt k V n α)) = _
  exact LinearEquiv.apply_symm_apply _ _

/-- Native Ext postcomposition and the actual Hom-complex homology map form the same square. -/
theorem residueExtHomologyEquiv_naturality {V W : ModuleCat.{max u v} k} (f : V ⟶ W)
    (n : ℕ) (α : Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n) :
    residueExtHomologyEquiv k W n
        (α.comp (Ext.mk₀ ((residueFunctor k).map f)) (add_zero n)) =
      HomologicalComplex.homologyMap (homComplexMap k f) n
        (residueExtHomologyEquiv k V n α) := by
  apply (homComplexHomologyIso k W n).toLinearEquiv.injective
  have hnat := congrArg (fun z => z (residueExtHomologyEquiv k V n α))
    (homComplexHomologyIso_naturality k f n)
  change (homComplexHomologyIso k W n).hom
      (residueExtHomologyEquiv k W n _) =
    (homComplexHomologyIso k W n).hom
      (HomologicalComplex.homologyMap (homComplexMap k f) n
        (residueExtHomologyEquiv k V n α))
  rw [residueExtHomologyEquiv_readout, hnat, residueExtHomologyEquiv_readout,
    residueExtEquivOfHasExt_naturality]

end ExtUniverse

/-- The standard Ext universe is earned by native enough projectives, with no smallness premise. -/
def residueExtEquiv (V : ModuleCat.{max u v} k) (n : ℕ) :
    letI : HasExt.{max u v} C := CategoryTheory.hasExt_of_enoughProjectives C
    Ext.{max u v} (residueULift.{u, v} k) ((residueFunctor k).obj V) n ≃ₗ[k] V := by
  letI : HasExt.{max u v} C := CategoryTheory.hasExt_of_enoughProjectives C
  exact residueExtEquivOfHasExt k V n

/-- The full native linear Ext functor on original coefficient modules is the identity in every degree. -/
def residueExtFunctorIso (n : ℕ) :
    letI : HasExt.{max u v} C := CategoryTheory.hasExt_of_enoughProjectives C
    residueFunctor.{u, v} k ⋙ linearExtFunctorObj k (residueULift.{u, v} k) n ≅
      𝟭 (ModuleCat.{max u v} k) := by
  letI : HasExt.{max u v} C := CategoryTheory.hasExt_of_enoughProjectives C
  refine NatIso.ofComponents (fun V => (residueExtEquivOfHasExt k V n).toModuleIso) ?_
  intro V W f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact residueExtEquivOfHasExt_naturality k f n α

end ModuleCat.TrivSqZeroExtPeriodic
