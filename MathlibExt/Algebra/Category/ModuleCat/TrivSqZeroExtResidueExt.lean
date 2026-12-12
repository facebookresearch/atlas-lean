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
# Ext from the dual-number residue over a commutative ring

Let `k : Type u` be a commutative ring and `V : ModuleCat.{max u v} k`. Write `A` for the
universe-lifted residue of `D = TrivSqZeroExt k k`, and regard `V` as a `D`-module through
the quotient `D → k`. Maps from the regular terms of the periodic resolution to `V` kill
epsilon multiplication, and all coboundaries vanish.

Evaluation at the lifted generator gives `Extⁿ_D(A,V) ≃ₗ[k] V` for every `n : ℕ`. The
forward class map is `ProjectiveResolution.extMk`. The equivalence is natural in
coefficient morphisms and intertwines source scalar precomposition with the `k`-scalar
action. The Hom-complex homology equivalence computes the corresponding cycle classes by
the same evaluation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe w u v

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k]

local notation "C" => ModuleCat.{max u v} (TrivSqZeroExt k k)
local notation "P" => projectiveResolutionULift.{u, v} k

/-- Precomposition by a regular-module scalar map multiplies evaluation at one by that scalar. -/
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

/-- The Ext class represented by the regular-module map associated to a coefficient vector in
degree `n`. -/
def residueValueClass.{w, u, v} (V : ModuleCat.{max u v} k) (n : ℕ) (x : V) :
    Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n :=
  P.extMk (n := n) ((regularHomEquiv k V).symm x) (n + 1) rfl (by
    rw [projectiveResolutionULift_d]
    exact differential_precompose_zero k V _)

/-- The class of a regular-module map is the class associated to its evaluation at the lifted
generator one. -/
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

/-- The coefficient-to-Ext class map as a `k`-linear map. -/
def residueValueClassLinearMap.{w, u, v} (V : ModuleCat.{max u v} k) (n : ℕ) :
    V →ₗ[k] Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n where
  toFun := residueValueClass k V n
  map_add' := residueValueClass_add k V n
  map_smul' := residueValueClass_smul k V n

/-- Zero classes have zero coefficient values, including the degree-zero case. -/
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

/-- For quotient-restricted coefficients `V` and an Ext universe `w`, the coefficient class map
is a `k`-linear equivalence in every nonnegative degree. -/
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

/-- The Ext equivalence evaluates the representing regular-module map at the lifted generator one. -/
theorem residueExtEquivOfHasExt_extMk (V : ModuleCat.{max u v} k) (n : ℕ)
    (f : regularULift.{u, v} k ⟶ (residueFunctor k).obj V) :
    residueExtEquivOfHasExt.{w} k V n
        (P.extMk (n := n) f (n + 1) rfl (by
          rw [projectiveResolutionULift_d]
          exact differential_precompose_zero k V f)) = regularHomEquiv k V f := by
  rw [← residueValueClass_regularHom, residueExtEquivOfHasExt_valueClass]

/-- Coefficient postcomposition sends the class of `x` to the class of its image under the
coefficient morphism. -/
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

/-- Source scalar precomposition sends the class of `x` to the class of its scalar multiple. -/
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

/-- The Ext equivalence intertwines source scalar precomposition with coefficient scalar
multiplication. -/
theorem residueExtEquivOfHasExt_sourceScalar (V : ModuleCat.{max u v} k) (c : k) (n : ℕ)
    (α : Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n) :
    residueExtEquivOfHasExt k V n
        ((Ext.mk₀ (scalarResidueMapULift.{u, v} k c)).comp α (zero_add n)) =
      c • residueExtEquivOfHasExt k V n α := by
  obtain ⟨x, rfl⟩ := residueValueClass_surjective k V n α
  rw [residueValueClass_sourceScalar]
  simp only [residueExtEquivOfHasExt_valueClass]

/-- Source scalar precomposition is the `k`-scalar action on residue Ext groups. -/
theorem sourceScalar_comp_eq_smul (V : ModuleCat.{max u v} k) (c : k) (n : ℕ)
    (α : Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n) :
    (Ext.mk₀ (scalarResidueMapULift.{u, v} k c)).comp α (zero_add n) = c • α := by
  apply (residueExtEquivOfHasExt k V n).injective
  rw [residueExtEquivOfHasExt_sourceScalar, map_smul]

/-- The equivalence between residue Ext and the homology of its coefficient Hom complex,
obtained from their evaluation equivalences. -/
def residueExtHomologyEquiv.{w, u, v} (V : ModuleCat.{max u v} k) (n : ℕ) :
    Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n ≃ₗ[k]
      (homComplex k V).homology n :=
  (residueExtEquivOfHasExt k V n).trans (homComplexHomologyIso k V n).symm.toLinearEquiv

/-- The Ext-to-homology equivalence sends a representing term map to its cycle class. -/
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

/-- The homology evaluation of an Ext class agrees with its coefficient value. -/
@[simp]
theorem residueExtHomologyEquiv_readout (V : ModuleCat.{max u v} k) (n : ℕ)
    (α : Ext.{w} (residueULift.{u, v} k) ((residueFunctor k).obj V) n) :
    (homComplexHomologyIso k V n).hom (residueExtHomologyEquiv k V n α) =
      residueExtEquivOfHasExt k V n α := by
  change (homComplexHomologyIso k V n).toLinearEquiv
    ((homComplexHomologyIso k V n).toLinearEquiv.symm
      (residueExtEquivOfHasExt k V n α)) = _
  exact LinearEquiv.apply_symm_apply _ _

/-- The Ext-to-homology equivalence commutes with coefficient postcomposition and the induced
Hom-complex homology map. -/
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

/-- The residue Ext equivalence in the Ext universe provided by enough projectives in the module
category. -/
def residueExtEquiv (V : ModuleCat.{max u v} k) (n : ℕ) :
    letI : HasExt.{max u v} C := CategoryTheory.hasExt_of_enoughProjectives C
    Ext.{max u v} (residueULift.{u, v} k) ((residueFunctor k).obj V) n ≃ₗ[k] V := by
  letI : HasExt.{max u v} C := CategoryTheory.hasExt_of_enoughProjectives C
  exact residueExtEquivOfHasExt k V n

/-- The residue Ext functor, after quotient restriction of coefficients, is naturally isomorphic
to the identity `k`-module functor in every nonnegative degree. -/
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
