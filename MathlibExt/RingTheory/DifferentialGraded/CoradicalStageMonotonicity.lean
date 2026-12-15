/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.RingTheory.DifferentialGraded.CoradicalStageNaturality
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Coradical-stage monotonicity

For a candidate `Δbar : C ⟶ C ⊗ C`, successive finite canonical iterates factor
through one another: `redComulPowFrom Δbar (n + 1)` equals `redComulPowFrom Δbar n`
followed by an explicit step factor assembled from the degree-zero inverse iso and
right-tensoring with `𝟙 C`, by induction using the successor computation and
`tensorHom` functoriality. Kernel lifting through `stageSubcomplex_lift` then yields
successor inclusions `Fₙ → Fₙ₊₁` and, via `Functor.OfSequence.map`, general
inclusions `Fₙ → Fₘ`, each with its inclusion triangle. The inclusions commute with
the induced `stageKernelMap` by target-kernel mono cancellation with the inclusion
triangles and `stageKernelMap_ι`.

## Maps and computation laws

* `stageStepFactor`: explicit step factor
  `tensorPowObj C (n + 1) ⟶ tensorPowObj C (n + 2)`, from the degree-zero inverse
  iso at `0` and `tensorHom _ (𝟙 C)` afterwards. The elementwise spanning-image criterion's
  one-step factorization reuses it.
* `stageStepFactor_spec`: `redComulPowFrom Δbar (n + 1)` equals
  `redComulPowFrom Δbar n` followed by the step factor. Used by the spanning-image criterion.
* `IsInFilt.stageMonoSucc`: successor stage inclusion via `stageSubcomplex_lift`.
* `IsInFilt.stageMonoSucc_ι`: successor inclusion triangle via
  `stageSubcomplex_lift_ι`.
* `stageMonoAux` (public auxiliary): `Functor.OfSequence.map` of the successor
  inclusions from `Fₙ` to `Fₙ₊ₖ`, normally accessed through `IsInFilt.stageMono`.
* `stageMonoAux_ι` (auxiliary): inclusion triangle for the `OfSequence` map.
* `IsInFilt.stageMono`: general stage inclusion for `n ≤ m` via
  `Functor.OfSequence.map`.
* `IsInFilt.stageMono_ι`: general inclusion triangle.
* `stageKernelMap_mono_naturality`: mono inclusions commute with `stageKernelMap`
  by target-mono cancellation.


-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [ComonObj C]

/-- Explicit step factor between consecutive tensor powers: at `0` the inverse of
the degree-zero iso followed by the first iterate; afterwards right-tensoring with
`𝟙 C`. Public for reuse by the elementwise chain-map candidate. -/
noncomputable def stageStepFactor
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) :
    ∀ n, tensorPowObj C (n + 1) ⟶ tensorPowObj C (n + 2)
  | 0 => (HomologicalComplex.leftUnitor C).symm.inv ≫
      redComulPowFrom Δbar (0 + 1)
  | n + 1 => HomologicalComplex.tensorHom (stageStepFactor Δbar n) (𝟙 C)

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Each iterate factors through the previous one via the step factor, by induction
using the successor computation and `tensorHom` functoriality. Public for
reuse by the elementwise chain-map candidate. -/
theorem stageStepFactor_spec
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) :
    ∀ n, redComulPowFrom Δbar (n + 1) =
      redComulPowFrom Δbar n ≫ stageStepFactor Δbar n := by
  intro n
  induction n with
  | zero =>
    have hRHS : redComulPowFrom Δbar 0 ≫ stageStepFactor Δbar 0 =
        redComulPowFrom Δbar 0 ≫
          ((HomologicalComplex.leftUnitor C).symm.inv ≫
            redComulPowFrom Δbar (0 + 1)) := rfl
    have hR0 : redComulPowFrom Δbar 0 =
        (HomologicalComplex.leftUnitor C).symm.hom :=
      redComulPowFrom_zero Δbar
    have h0 : redComulPowFrom Δbar 0 ≫
        (HomologicalComplex.leftUnitor C).symm.inv = 𝟙 C := by
      rw [hR0]
      exact Iso.hom_inv_id (HomologicalComplex.leftUnitor C).symm
    have hCalc : redComulPowFrom Δbar 0 ≫ stageStepFactor Δbar 0 =
        redComulPowFrom Δbar (0 + 1) :=
      calc redComulPowFrom Δbar 0 ≫ stageStepFactor Δbar 0
          = redComulPowFrom Δbar 0 ≫ ((HomologicalComplex.leftUnitor C).symm.inv ≫
            redComulPowFrom Δbar (0 + 1)) := hRHS
        _ = (redComulPowFrom Δbar 0 ≫
            (HomologicalComplex.leftUnitor C).symm.inv) ≫
            redComulPowFrom Δbar (0 + 1) :=
          (Category.assoc _ _ _).symm
        _ = 𝟙 C ≫ redComulPowFrom Δbar (0 + 1) :=
          congrArg (fun x => x ≫ redComulPowFrom Δbar (0 + 1)) h0
        _ = redComulPowFrom Δbar (0 + 1) := Category.id_comp _
    exact hCalc.symm
  | succ n ih =>
    have hPow : redComulPowFrom Δbar (n + 1 + 1) =
        Δbar ≫ HomologicalComplex.tensorHom (redComulPowFrom Δbar (n + 1))
          (𝟙 C) := rfl
    have hRHS : redComulPowFrom Δbar (n + 1) ≫ stageStepFactor Δbar (n + 1) =
        (Δbar ≫ HomologicalComplex.tensorHom (redComulPowFrom Δbar n) (𝟙 C)) ≫
          HomologicalComplex.tensorHom (stageStepFactor Δbar n) (𝟙 C) := rfl
    rw [hPow, hRHS, Category.assoc,
      HomologicalComplex.tensorHom_comp_tensorHom, Category.comp_id, ← ih]

/-- Successor stage inclusion `Fₙ → Fₙ₊₁` by lifting the stage inclusion through the
next stage kernel; the step factorization makes the lift obligation vanish. Monotonicity
uses only the recursive `redComulPowFrom` factorization and does not require
coassociativity. -/
noncomputable def IsInFilt.stageMonoSucc
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n : ℕ) :
    IsInFilt.stageSubcomplex Δbar n ⟶ IsInFilt.stageSubcomplex Δbar (n + 1) :=
  IsInFilt.stageSubcomplex_lift Δbar (n + 1) (IsInFilt.stageSubcomplexι Δbar n) (by
    simp only [stageStepFactor_spec Δbar (n + 1), ← Category.assoc,
      IsInFilt.stageSubcomplex_condition, zero_comp])

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Inclusion triangle for the successor stage inclusion. -/
theorem IsInFilt.stageMonoSucc_ι
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n : ℕ) :
    IsInFilt.stageMonoSucc Δbar n ≫
        IsInFilt.stageSubcomplexι Δbar (n + 1) =
      IsInFilt.stageSubcomplexι Δbar n := by
  unfold IsInFilt.stageMonoSucc
  exact IsInFilt.stageSubcomplex_lift_ι Δbar (n + 1) _ _

/-- Auxiliary `OfSequence` map for the general stage inclusion: the composite of
successor inclusions from `Fₙ` to `Fₙ₊ₖ`. Public auxiliary infrastructure
normally accessed through `IsInFilt.stageMono`. -/
noncomputable def stageMonoAux
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n : ℕ) : ∀ k,
    IsInFilt.stageSubcomplex Δbar n ⟶ IsInFilt.stageSubcomplex Δbar (n + k) :=
  fun k => Functor.OfSequence.map (fun k => IsInFilt.stageMonoSucc Δbar k) n (n + k)
    (Nat.le_add_right n k)

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Inclusion triangle for the `OfSequence` map. -/
private theorem stageMonoAux_ι
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n : ℕ) : ∀ k,
    stageMonoAux Δbar n k ≫ IsInFilt.stageSubcomplexι Δbar (n + k) =
      IsInFilt.stageSubcomplexι Δbar n
  | 0 => by
    have hAux : stageMonoAux Δbar n 0 =
        Functor.OfSequence.map (fun k => IsInFilt.stageMonoSucc Δbar k) n n (by lia) :=
      rfl
    have hIota : IsInFilt.stageSubcomplexι Δbar (n + 0) =
        IsInFilt.stageSubcomplexι Δbar n := rfl
    calc stageMonoAux Δbar n 0 ≫ IsInFilt.stageSubcomplexι Δbar (n + 0)
        = Functor.OfSequence.map (fun k => IsInFilt.stageMonoSucc Δbar k) n n (by lia) ≫
          IsInFilt.stageSubcomplexι Δbar n := by rw [hAux, hIota]
        _ = 𝟙 _ ≫ IsInFilt.stageSubcomplexι Δbar n := by
          rw [Functor.OfSequence.map_id]
        _ = IsInFilt.stageSubcomplexι Δbar n := Category.id_comp _
  | k + 1 => by
    have hle1 : n ≤ n + k := Nat.le_add_right n k
    have hle2 : n + k ≤ (n + k) + 1 := Nat.le_succ _
    have hComp := Functor.OfSequence.map_comp
      (fun k => IsInFilt.stageMonoSucc Δbar k) n (n + k) ((n + k) + 1) hle1 hle2
    have hSucc := Functor.OfSequence.map_le_succ
      (fun k => IsInFilt.stageMonoSucc Δbar k) (n + k)
    have hMapEq : stageMonoAux Δbar n (k + 1) =
        Functor.OfSequence.map (fun k => IsInFilt.stageMonoSucc Δbar k)
          n ((n + k) + 1) (hle1.trans hle2) := rfl
    have hIotaEq : IsInFilt.stageSubcomplexι Δbar (n + (k + 1)) =
        IsInFilt.stageSubcomplexι Δbar ((n + k) + 1) := rfl
    have hAuxEq : Functor.OfSequence.map (fun k => IsInFilt.stageMonoSucc Δbar k)
        n (n + k) hle1 = stageMonoAux Δbar n k := rfl
    calc stageMonoAux Δbar n (k + 1) ≫ IsInFilt.stageSubcomplexι Δbar (n + (k + 1))
        = Functor.OfSequence.map (fun k => IsInFilt.stageMonoSucc Δbar k)
            n ((n + k) + 1) (hle1.trans hle2) ≫
          IsInFilt.stageSubcomplexι Δbar ((n + k) + 1) := by rw [hMapEq, hIotaEq]
        _ = (Functor.OfSequence.map (fun k => IsInFilt.stageMonoSucc Δbar k)
            n (n + k) hle1 ≫ Functor.OfSequence.map
            (fun k => IsInFilt.stageMonoSucc Δbar k) (n + k) ((n + k) + 1) hle2) ≫
          IsInFilt.stageSubcomplexι Δbar ((n + k) + 1) := by rw [← hComp]
        _ = (Functor.OfSequence.map (fun k => IsInFilt.stageMonoSucc Δbar k)
            n (n + k) hle1 ≫ IsInFilt.stageMonoSucc Δbar (n + k)) ≫
          IsInFilt.stageSubcomplexι Δbar ((n + k) + 1) := by rw [hSucc]
        _ = Functor.OfSequence.map (fun k => IsInFilt.stageMonoSucc Δbar k)
            n (n + k) hle1 ≫ (IsInFilt.stageMonoSucc Δbar (n + k) ≫
          IsInFilt.stageSubcomplexι Δbar ((n + k) + 1)) := by rw [Category.assoc]
        _ = Functor.OfSequence.map (fun k => IsInFilt.stageMonoSucc Δbar k)
            n (n + k) hle1 ≫ IsInFilt.stageSubcomplexι Δbar (n + k) := by
          rw [IsInFilt.stageMonoSucc_ι]
        _ = stageMonoAux Δbar n k ≫ IsInFilt.stageSubcomplexι Δbar (n + k) := by
          rw [hAuxEq]
        _ = IsInFilt.stageSubcomplexι Δbar n := stageMonoAux_ι Δbar n k

/-- General stage inclusion `Fₙ → Fₘ` for `n ≤ m` via `Functor.OfSequence.map`
of the successor inclusions. -/
noncomputable def IsInFilt.stageMono
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n m : ℕ) (h : n ≤ m) :
      IsInFilt.stageSubcomplex Δbar n ⟶ IsInFilt.stageSubcomplex Δbar m :=
  Functor.OfSequence.map (fun k => IsInFilt.stageMonoSucc Δbar k) n m h

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- General inclusion triangle. -/
theorem IsInFilt.stageMono_ι
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n m : ℕ) (h : n ≤ m) :
    IsInFilt.stageMono Δbar n m h ≫ IsInFilt.stageSubcomplexι Δbar m =
      IsInFilt.stageSubcomplexι Δbar n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold IsInFilt.stageMono
  exact stageMonoAux_ι Δbar n k

/-- Mono inclusions commute with the induced stage-kernel map over a
coaugmentation-preserving comonoid map, by target-kernel mono cancellation. -/
theorem stageKernelMap_mono_naturality
    {D : CochainComplex (ModuleCat R) ℤ} [ComonObj D]
    {ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C}
    {ηD : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ D}
    {ΔbarC : C ⟶ HomologicalComplex.tensorObj C C}
    {ΔbarD : D ⟶ HomologicalComplex.tensorObj D D}
    (hRedC : IsRedComul ηC ΔbarC) (hRedD : IsRedComul ηD ΔbarD)
    (u : C ⟶ D) [IsComonHom u]
    (hη : ηC ≫ u = ηD) (n m : ℕ) (hnm : n ≤ m) :
    stageKernelMap hRedC hRedD u hη n ≫
        IsInFilt.stageMono ΔbarD n m hnm =
      IsInFilt.stageMono ΔbarC n m hnm ≫
        stageKernelMap hRedC hRedD u hη m := by
  apply (cancel_mono (kernel.ι (redComulPowFrom ΔbarD (m + 1)))).1
  change (stageKernelMap hRedC hRedD u hη n ≫
        IsInFilt.stageMono ΔbarD n m hnm) ≫
        IsInFilt.stageSubcomplexι ΔbarD m =
      (IsInFilt.stageMono ΔbarC n m hnm ≫
        stageKernelMap hRedC hRedD u hη m) ≫
        IsInFilt.stageSubcomplexι ΔbarD m
  rw [Category.assoc, Category.assoc, IsInFilt.stageMono_ι, stageKernelMap_ι,
    stageKernelMap_ι, ← Category.assoc, IsInFilt.stageMono_ι]

end CochainComplex
