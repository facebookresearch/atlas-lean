/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution

/-!
# The regular-module periodic resolution of the dual-number residue

For a commutative ring `k`, put `D = TrivSqZeroExt k k`. Multiplication by `ε = (0,1)` on
the regular `D`-module sends `(a,b)` to `(0,a)`. Its image equals its kernel, and the
quotient augmentation is `(a,b) ↦ a`.

These maps define an augmented chain complex with the regular module in every nonnegative
degree and residue `k`, acted on through the quotient `D → k`, in degree zero. Each term
is free of rank one. Exactness of epsilon multiplication and the quotient augmentation
makes this complex a projective resolution of the residue.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k]

/-- The regular module used in every degree. -/
abbrev regular : ModuleCat.{u} (TrivSqZeroExt k k) :=
  ModuleCat.of (TrivSqZeroExt k k) (TrivSqZeroExt k k)

/-- The residue `k` as a `TrivSqZeroExt k k`-module through the first-coordinate quotient. -/
abbrev residue : ModuleCat.{u} (TrivSqZeroExt k k) :=
  (ModuleCat.restrictScalars (TrivSqZeroExt.fstHom k k k).toRingHom).obj (ModuleCat.of k k)

/-- Multiplication by epsilon on the regular dual-number module. -/
def differential : regular k ⟶ regular k :=
  ModuleCat.ofHom ((TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) •
    (LinearMap.id : TrivSqZeroExt k k →ₗ[TrivSqZeroExt k k] TrivSqZeroExt k k))

@[simp]
theorem differential_apply (r : TrivSqZeroExt k k) :
    differential k r = TrivSqZeroExt.inr r.fst := by
  apply TrivSqZeroExt.ext
  · change ((TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) * r).fst = 0
    simp
  · change ((TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) * r).snd = r.fst
    simp [smul_eq_mul]

/-- The first-coordinate quotient as a linear map to the residue module. -/
def quotientAugmentation : regular k ⟶ residue k :=
  ModuleCat.ofHom (X := regular k) (Y := residue k)
    { toFun := (TrivSqZeroExt.fstHom k k k).toRingHom
      map_add' := fun x y => map_add (TrivSqZeroExt.fstHom k k k).toRingHom x y
      map_smul' := fun x y => by
        change (TrivSqZeroExt.fstHom k k k).toRingHom (x * y) =
          (TrivSqZeroExt.fstHom k k k).toRingHom x *
            (TrivSqZeroExt.fstHom k k k).toRingHom y
        exact map_mul (TrivSqZeroExt.fstHom k k k).toRingHom x y }

@[simp]
theorem quotientAugmentation_apply (r : TrivSqZeroExt k k) :
    quotientAugmentation k r = r.fst := rfl

theorem quotientAugmentation_surjective : Function.Surjective (quotientAugmentation k) := by
  intro a
  exact ⟨TrivSqZeroExt.inl a, rfl⟩

instance quotientAugmentation_epi : Epi (quotientAugmentation k) :=
  (ModuleCat.epi_iff_surjective _).2 (quotientAugmentation_surjective k)

@[reassoc (attr := simp)]
theorem differential_comp_differential : differential k ≫ differential k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change differential k (differential k r) = (0 : TrivSqZeroExt k k)
  rw [differential_apply k (differential k r), differential_apply k r,
    TrivSqZeroExt.fst_inr, TrivSqZeroExt.inr_zero]

@[reassoc (attr := simp)]
theorem differential_comp_quotientAugmentation :
    differential k ≫ quotientAugmentation k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change quotientAugmentation k (differential k r) = (0 : k)
  rw [quotientAugmentation_apply k (differential k r), differential_apply k r,
    TrivSqZeroExt.fst_inr]

/-- A kernel vector `(0,b)` has the explicit preimage `(b,0)`. -/
theorem differential_exact :
    (ShortComplex.mk (differential k) (differential k)
      (differential_comp_differential k)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro r hr
  change differential k r = (0 : TrivSqZeroExt k k) at hr
  have hf : r.fst = 0 := by
    have h := congrArg TrivSqZeroExt.snd hr
    rw [differential_apply k r] at h
    simpa only [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] using h
  refine ⟨TrivSqZeroExt.inl r.snd, ?_⟩
  rw [differential_apply, TrivSqZeroExt.fst_inl]
  exact TrivSqZeroExt.ext hf.symm rfl

/-- The image of epsilon multiplication equals its kernel. -/
theorem differential_range_eq_ker :
    LinearMap.range (differential k).hom = LinearMap.ker (differential k).hom :=
  (differential_exact k).moduleCat_range_eq_ker

/-- The epsilon differential and quotient augmentation form an exact pair. -/
theorem quotientAugmentation_exact :
    (ShortComplex.mk (differential k) (quotientAugmentation k)
      (differential_comp_quotientAugmentation k)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro r hr
  change quotientAugmentation k r = (0 : k) at hr
  have hf : r.fst = 0 := by
    rw [quotientAugmentation_apply k r] at hr
    exact hr
  refine ⟨TrivSqZeroExt.inl r.snd, ?_⟩
  rw [differential_apply, TrivSqZeroExt.fst_inl]
  exact TrivSqZeroExt.ext hf.symm rfl

/-- The chain complex has the regular module and epsilon differential in every degree. -/
def complex : ChainComplex (ModuleCat.{u} (TrivSqZeroExt k k)) ℕ :=
  ChainComplex.of (fun _ => regular k) (fun _ => differential k)
    (fun _ => differential_comp_differential k)

@[simp]
theorem complex_X (n : ℕ) : (complex k).X n = regular k := rfl

@[simp]
theorem complex_d (n : ℕ) : (complex k).d (n + 1) n = differential k := by
  change ChainComplex.of.d (fun _ => regular k) (fun _ => differential k)
    (n + 1) n = differential k
  exact ChainComplex.of_d (fun _ => regular k) (fun _ => differential k) n

@[simp]
theorem complex_d_zero_zero : (complex k).d 0 0 = 0 :=
  (complex k).shape 0 0 (by simp)

/-- Each term of the periodic complex is projective, being a rank-one free module. -/
instance complex_projective (n : ℕ) : Projective ((complex k).X n) := by
  change Projective (ModuleCat.of (TrivSqZeroExt k k) (TrivSqZeroExt k k))
  infer_instance

/-- The periodic complex is exact in every positive chain degree. -/
theorem complex_exactAt_succ (n : ℕ) : (complex k).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  change (ShortComplex.mk ((complex k).d (n + 1 + 1) (n + 1))
    ((complex k).d (n + 1) n) _).Exact
  simpa only [complex_X, complex_d] using differential_exact k

/-- The quotient augmentation as a chain map to the residue concentrated in degree zero. -/
def augmentation : complex k ⟶ (ChainComplex.single₀ _).obj (residue k) :=
  (ChainComplex.toSingle₀Equiv (complex k) (residue k)).symm
    ⟨quotientAugmentation k, by
      change differential k ≫ quotientAugmentation k = 0
      exact differential_comp_quotientAugmentation k⟩

@[simp]
theorem augmentation_f_zero : (augmentation k).f 0 = quotientAugmentation k := by
  simp [augmentation]

@[simp]
theorem augmentation_f_succ (n : ℕ) : (augmentation k).f (n + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_tgt _ _

/-- The epsilon complex with quotient augmentation is a projective resolution of the residue. -/
def projectiveResolution : ProjectiveResolution (residue k) where
  complex := complex k
  projective n := complex_projective k n
  hasHomology _ := inferInstance
  π := augmentation k
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff]
        apply (ShortComplex.quasiIso_iff_of_zeros'
          ((HomologicalComplex.shortComplexFunctor'
            (ModuleCat.{u} (TrivSqZeroExt k k)) (ComplexShape.down ℕ) 1 0 0).map
              (augmentation k))
          (by change (complex k).d 0 0 = 0; exact complex_d_zero_zero k)
          (by
            change ((ChainComplex.single₀ _).obj (residue k)).d 1 0 = 0
            exact HomologicalComplex.single_obj_d
              (V := ModuleCat.{u} (TrivSqZeroExt k k)) (c := ComplexShape.down ℕ)
              0 (residue k) 1 0)
          (by
            change ((ChainComplex.single₀ _).obj (residue k)).d 0 0 = 0
            exact HomologicalComplex.single_obj_d
              (V := ModuleCat.{u} (TrivSqZeroExt k k)) (c := ComplexShape.down ℕ)
              0 (residue k) 0 0)).2
        constructor
        · change (ShortComplex.mk ((complex k).d 1 0) ((augmentation k).f 0) _).Exact
          simpa only [complex_X, complex_d, augmentation_f_zero] using
            quotientAugmentation_exact k
        · change Epi ((augmentation k).f 0)
          rw [augmentation_f_zero]
          infer_instance
    | succ n =>
        apply (_root_.quasiIsoAt_iff_exactAt' (augmentation k) (n + 1)
          (by apply ChainComplex.exactAt_succ_single_obj)).2
        exact complex_exactAt_succ k n⟩

end ModuleCat.TrivSqZeroExtPeriodic
