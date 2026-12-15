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

public import MathlibExt.RingTheory.DifferentialGraded.CoradicalStageDiagram

/-!
# Stabilization of coradical stages

A zero finite reduced-comultiplication iterate remains zero at all later
stages. The stage inclusions then become isomorphisms, and the original
stage diagram is eventually constant. These laws take the equality of the
original iterate as their hypothesis and use its recursive factorization.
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

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- A uniform zero persists under further iteration: once
`redComulPowFrom Δbar (n + 1) = 0`, every `redComulPowFrom Δbar (n + 1 + k)`
vanishes by induction through `tensorHom` of zero. -/
theorem redComulPowFrom_uniform_zero_add
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    {n : ℕ} (hn : redComulPowFrom Δbar (n + 1) = 0)
    (k : ℕ) : redComulPowFrom Δbar (n + 1 + k) = 0 := by
  induction k with
  | zero =>
    have h0 : n + 1 + 0 = n + 1 := by omega
    rw [h0]
    exact hn
  | succ k ih =>
    have hAdd : n + 1 + (k + 1) = (n + 1 + k) + 1 := by omega
    rw [hAdd, redComulPowFrom_succ]
    rw [ih, zero_tensorHom, comp_zero]

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Every iterate at or above a uniform stage vanishes. -/
theorem redComulPowFrom_uniform_zero_of_le
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    {n : ℕ} (hn : redComulPowFrom Δbar (n + 1) = 0)
    {m : ℕ} (h : n ≤ m) : redComulPowFrom Δbar (m + 1) = 0 := by
  have heq : m + 1 = n + 1 + (m - n) := by omega
  rw [heq]
  exact redComulPowFrom_uniform_zero_add Δbar hn (m - n)

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- The stage inclusion is an isomorphism when its own iterate vanishes, via
the kernel lift of the identity. -/
theorem IsInFilt.stageSubcomplexι_isIso
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n : ℕ) (hZero : redComulPowFrom Δbar (n + 1) = 0) :
    IsIso (IsInFilt.stageSubcomplexι Δbar n) := by
  change IsIso (kernel.ι (redComulPowFrom Δbar (n + 1)))
  rw [hZero]
  exact kernel.ι_zero_isIso

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Above a uniform bound every general stage inclusion is an isomorphism,
from the two kernel-of-zero inverses and the inclusion triangle. -/
theorem IsInFilt.stageMono_isIso_of_uniform
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n m : ℕ) (h : n ≤ m)
    (hn : redComulPowFrom Δbar (n + 1) = 0) :
    IsIso (IsInFilt.stageMono Δbar n m h) := by
  have hm : redComulPowFrom Δbar (m + 1) = 0 :=
    redComulPowFrom_uniform_zero_of_le Δbar hn h
  have hN : IsIso (IsInFilt.stageSubcomplexι Δbar n) :=
    IsInFilt.stageSubcomplexι_isIso Δbar n hn
  have hM : IsIso (IsInFilt.stageSubcomplexι Δbar m) :=
    IsInFilt.stageSubcomplexι_isIso Δbar m hm
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ hM hN
    (IsInFilt.stageMono_ι Δbar n m h)

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Above a uniform bound every successor inclusion is an isomorphism, by
identifying the general inclusion at `m = n + 1` with `stageMonoSucc`. -/
theorem IsInFilt.stageMonoSucc_isIso_of_uniform
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n : ℕ) (hn : redComulPowFrom Δbar (n + 1) = 0) :
    IsIso (IsInFilt.stageMonoSucc Δbar n) := by
  have hMono : IsIso
      (IsInFilt.stageMono Δbar n (n + 1) (Nat.le_add_right n 1)) :=
    IsInFilt.stageMono_isIso_of_uniform Δbar n (n + 1)
      (Nat.le_add_right n 1) hn
  have hEq : IsInFilt.stageMono Δbar n (n + 1) (Nat.le_add_right n 1) =
      IsInFilt.stageMonoSucc Δbar n := by
    unfold IsInFilt.stageMono
    exact Functor.OfSequence.map_le_succ (fun k => IsInFilt.stageMonoSucc Δbar k) n
  rw [hEq] at hMono
  exact hMono

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- The covariant `ℕ`-diagram stabilizes at successors above a uniform bound:
its successor map is the successor inclusion, hence an iso. -/
theorem IsInFilt.stageDiagram_succ_isIso_of_uniform
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n : ℕ) (hn : redComulPowFrom Δbar (n + 1) = 0) :
    IsIso ((IsInFilt.stageDiagram Δbar).map
      (homOfLE (Nat.le_add_right n 1))) := by
  rw [IsInFilt.stageDiagram_map_succ]
  exact IsInFilt.stageMonoSucc_isIso_of_uniform Δbar n hn

/-- A zero iterate gives a preimage in the fixed coradical stage in every degree. -/
theorem IsInFilt.uniformStage_preimage
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (n : ℕ) (hn : redComulPowFrom Δbar (n + 1) = 0)
    (i : ℤ) (x : ↥(C.X i)) :
    ∃ y : ↥((IsInFilt.stageSubcomplex Δbar n).X i),
      ((IsInFilt.stageSubcomplexι Δbar n).f i) y = x := by
  have hx : IsInFilt Δbar n i x := by
    change ((redComulPowFrom Δbar (n + 1)).f i) x = 0
    rw [hn, HomologicalComplex.zero_f]
  exact IsInFilt.stage_exists_of_mem Δbar n i x hx

end CochainComplex
