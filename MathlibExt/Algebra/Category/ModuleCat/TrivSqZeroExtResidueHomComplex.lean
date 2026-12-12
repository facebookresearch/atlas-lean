/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.TrivSqZeroExtPeriodicProjectiveUlift
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# The actual Hom complex of the periodic residue resolution

Restriction along the dual-number quotient gives a module on which
epsilon acts by zero. Native evaluation at the lifted unit identifies maps
from the lifted regular module with the original coefficient
module. The native linear Yoneda image of the opposite resolution has
zero differentials, and its actual cycles quotient is read by that same
evaluation. Original coefficient maps act by postcomposition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ModuleCat.Algebra

universe u v

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k]

/-- Coefficients retain the native restriction action through the original quotient. -/
abbrev residueFunctor : ModuleCat.{max u v} k ⥤ ModuleCat.{max u v} (TrivSqZeroExt k k) :=
  ModuleCat.restrictScalars (TrivSqZeroExt.fstHom k k k).toRingHom

@[simp]
theorem residueFunctor_smul (V : ModuleCat.{max u v} k) (r : TrivSqZeroExt k k) (x : V) :
    r • (x : (residueFunctor k).obj V) = r.fst • x := rfl

@[simp]
theorem residueFunctor_epsilon_smul (V : ModuleCat.{max u v} k)
    (x : (residueFunctor k).obj V) :
    (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) • x = 0 := by
  rw [residueFunctor_smul, TrivSqZeroExt.fst_inr, zero_smul]

/-- Native regular-module evaluation is the actual additive Hom equivalence. -/
def regularHomAddEquiv (V : ModuleCat.{max u v} k) :
    (regularULift.{u, v} k ⟶ (residueFunctor k).obj V) ≃+ V :=
  (ModuleCat.homAddEquiv : (regularULift.{u, v} k ⟶ (residueFunctor k).obj V) ≃+
      (regularULift.{u, v} k →ₗ[TrivSqZeroExt k k] (residueFunctor k).obj V)).trans
    (((ULift.moduleEquiv : regularULift.{u, v} k ≃ₗ[TrivSqZeroExt k k] regular k).
        arrowCongrAddEquiv (LinearEquiv.refl (TrivSqZeroExt k k) ((residueFunctor k).obj V))).trans
      (LinearMap.ringLmapEquivSelf (TrivSqZeroExt k k) (TrivSqZeroExt k k)
        ((residueFunctor k).obj V)).toAddEquiv)

@[simp]
theorem regularHomAddEquiv_apply (V : ModuleCat.{max u v} k)
    (f : regularULift.{u, v} k ⟶ (residueFunctor k).obj V) :
    regularHomAddEquiv k V f = f (ULift.up 1) := rfl

/-- The original k-action agrees with the native linear category action after quotient restriction. -/
def regularHomEquiv (V : ModuleCat.{max u v} k) :
    (regularULift.{u, v} k ⟶ (residueFunctor k).obj V) ≃ₗ[k] V where
  __ := regularHomAddEquiv k V
  map_smul' a f := by
    change algebraMap k (TrivSqZeroExt k k) a •
        (f (ULift.up 1) : (residueFunctor k).obj V) = a • (f (ULift.up 1) : V)
    rw [residueFunctor_smul]
    simp [TrivSqZeroExt.algebraMap_eq_inl]

@[simp]
theorem regularHomEquiv_apply (V : ModuleCat.{max u v} k)
    (f : regularULift.{u, v} k ⟶ (residueFunctor k).obj V) :
    regularHomEquiv k V f = f (ULift.up 1) := rfl

@[simp]
theorem regularHomEquiv_symm_apply (V : ModuleCat.{max u v} k) (x : V)
    (r : regularULift.{u, v} k) : (regularHomEquiv k V).symm x r = r.down.fst • x := rfl

/-- The native Hom inverse acts on the same vector under original coefficient maps. -/
theorem regularHomEquiv_naturality {V W : ModuleCat.{max u v} k} (f : V ⟶ W)
    (g : regularULift.{u, v} k ⟶ (residueFunctor k).obj V) :
    regularHomEquiv k W (g ≫ (residueFunctor k).map f) = f (regularHomEquiv k V g) := rfl

/-- Every actual regular-module map kills epsilon precomposition on restricted coefficients. -/
theorem differential_precompose_zero (V : ModuleCat.{max u v} k)
    (f : regularULift.{u, v} k ⟶ (residueFunctor k).obj V) :
    differentialULift.{u, v} k ≫ f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  cases r with
  | up r =>
      change f (differentialULift.{u, v} k (ULift.up r)) = 0
      rw [differentialULift_apply]
      have h := f.hom.map_smul (TrivSqZeroExt.inr (1 : k)) (ULift.up r)
      rw [regularULift_smul] at h
      have hd : (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) * r =
          TrivSqZeroExt.inr r.fst := by
        change differential k r = TrivSqZeroExt.inr r.fst
        exact differential_apply k r
      rw [hd] at h
      simpa only [residueFunctor_epsilon_smul] using h

/-- This is the native linear Yoneda image of the actual opposite resolution. -/
def homComplex (V : ModuleCat.{max u v} k) :
    HomologicalComplex (ModuleCat.{max u v} k) (ComplexShape.down ℕ).symm :=
  (((linearYoneda k (ModuleCat.{max u v} (TrivSqZeroExt k k))).obj
    ((residueFunctor k).obj V)).mapHomologicalComplex (ComplexShape.down ℕ).symm).obj
      (projectiveResolutionULift.{u, v} k).complex.op

@[simp]
theorem homComplex_X (V : ModuleCat.{max u v} k) (n : ℕ) :
    (homComplex k V).X n =
      ModuleCat.of k (regularULift.{u, v} k ⟶ (residueFunctor k).obj V) := rfl

/-- Both the epsilon and the off-shape branches of the actual Hom differential vanish. -/
@[simp]
theorem homComplex_d (V : ModuleCat.{max u v} k) (i j : ℕ) : (homComplex k V).d i j = 0 := by
  change ((linearYoneda k (ModuleCat.{max u v} (TrivSqZeroExt k k))).obj
    ((residueFunctor k).obj V)).map ((projectiveResolutionULift.{u, v} k).complex.d j i).op = 0
  by_cases h : j = i + 1
  · subst j
    rw [projectiveResolutionULift_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change differentialULift.{u, v} k ≫ f = 0
    exact differential_precompose_zero k V f
  · have hs : (complex k).d j i = 0 := ChainComplex.of_d_ne _ _ h
    have hz : (projectiveResolutionULift.{u, v} k).complex.d j i = 0 := by
      change (ModuleCat.uliftFunctor.{v, u} (TrivSqZeroExt k k)).map ((complex k).d j i) = 0
      rw [hs, Functor.map_zero]
    rw [hz, op_zero, Functor.map_zero]

/-- The native zero-differential homology data uses the actual Hom term. -/
def homComplexHomologyData (V : ModuleCat.{max u v} k) (n : ℕ) :
    ((homComplex k V).sc n).HomologyData :=
  ShortComplex.HomologyData.ofZeros _ (homComplex_d k V _ _) (homComplex_d k V _ _)

/-- The cycles chart is the original cycles inclusion, since the chosen kernel map is identity. -/
theorem homComplexHomologyData_cyclesIso_hom (V : ModuleCat.{max u v} k) (n : ℕ) :
    (homComplexHomologyData k V n).left.cyclesIso.hom = (homComplex k V).iCycles n := by
  simpa only [homComplexHomologyData, ShortComplex.HomologyData.ofZeros,
    ShortComplex.LeftHomologyData.ofZeros, Category.comp_id] using
      (homComplexHomologyData k V n).left.cyclesIso_hom_comp_i

/-- Actual native homology of the Hom complex is identified by evaluation at one. -/
def homComplexHomologyIso (V : ModuleCat.{max u v} k) (n : ℕ) :
    (homComplex k V).homology n ≅ V :=
  (homComplexHomologyData k V n).left.homologyIso ≪≫ (regularHomEquiv k V).toModuleIso

/-- The native homology quotient retains the actual cycles inclusion and regular Hom readout. -/
@[reassoc]
theorem homologyπ_homComplexHomologyIso (V : ModuleCat.{max u v} k) (n : ℕ) :
    (homComplex k V).homologyπ n ≫ (homComplexHomologyIso k V n).hom =
      (homComplex k V).iCycles n ≫ (regularHomEquiv k V).toModuleIso.hom := by
  dsimp only [homComplexHomologyIso, Iso.trans_hom]
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  change (homComplexHomologyData k V n).left.cyclesIso.hom ≫
      𝟙 _ ≫ (regularHomEquiv k V).toModuleIso.hom = _
  rw [Category.id_comp, homComplexHomologyData_cyclesIso_hom]

/-- The original term map defines a class through the actual cycles quotient. -/
def homologyClass (V : ModuleCat.{max u v} k) (n : ℕ)
    (f : regularULift.{u, v} k ⟶ (residueFunctor k).obj V) : (homComplex k V).homology n :=
  ((homComplexHomologyData k V n).left.cyclesIso.inv ≫ (homComplex k V).homologyπ n) f

@[simp]
theorem homologyClass_readout (V : ModuleCat.{max u v} k) (n : ℕ)
    (f : regularULift.{u, v} k ⟶ (residueFunctor k).obj V) :
    (homComplexHomologyIso k V n).hom (homologyClass k V n f) = regularHomEquiv k V f := by
  have he : (homComplexHomologyData k V n).left.cyclesIso.inv ≫
      (homComplex k V).homologyπ n ≫ (homComplexHomologyIso k V n).hom =
        (regularHomEquiv k V).toModuleIso.hom := by
    rw [homologyπ_homComplexHomologyIso,
      ← homComplexHomologyData_cyclesIso_hom, Iso.inv_hom_id_assoc]
  exact congrArg (fun g => g f) he

/-- Coefficient maps are the native linear-Yoneda maps on the same opposite resolution. -/
def homComplexMap {V W : ModuleCat.{max u v} k} (f : V ⟶ W) : homComplex k V ⟶ homComplex k W :=
  ((NatTrans.mapHomologicalComplex
    ((linearYoneda k (ModuleCat.{max u v} (TrivSqZeroExt k k))).map ((residueFunctor k).map f))
      (ComplexShape.down ℕ).symm).app (projectiveResolutionULift.{u, v} k).complex.op)

@[reassoc]
theorem homComplexMap_regularHomEquiv {V W : ModuleCat.{max u v} k} (f : V ⟶ W) (n : ℕ) :
    (homComplexMap k f).f n ≫ (regularHomEquiv k W).toModuleIso.hom =
      (regularHomEquiv k V).toModuleIso.hom ≫ f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  exact regularHomEquiv_naturality k f g

/-- The native homology map preserves the actual coefficient evaluation chart. -/
@[reassoc]
theorem homComplexHomologyIso_naturality {V W : ModuleCat.{max u v} k} (f : V ⟶ W) (n : ℕ) :
    HomologicalComplex.homologyMap (homComplexMap k f) n ≫
        (homComplexHomologyIso k W n).hom =
      (homComplexHomologyIso k V n).hom ≫ f := by
  apply (cancel_epi ((homComplex k V).homologyπ n)).1
  simp only [Category.assoc]
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_homComplexHomologyIso, homologyπ_homComplexHomologyIso_assoc,
    HomologicalComplex.cyclesMap_i_assoc, homComplexMap_regularHomEquiv]

end ModuleCat.TrivSqZeroExtPeriodic
