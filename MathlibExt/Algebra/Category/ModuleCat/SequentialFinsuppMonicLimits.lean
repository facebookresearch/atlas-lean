/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Category.ModuleCat.SequentialFinsuppLimitComparison

/-!
# Monomorphic inverse systems earn finitely supported coefficient commutation

If each original restriction to stage zero is monomorphic, compatibility
makes every stage coefficient support bounded by the actual stage-zero
support. The uniform-support image criterion therefore proves surjectivity
of the original native comparison. Its already earned injectivity gives
the actual ordinary-limit isomorphism.

Monomorphic adjacent bonds imply the stage-zero condition by their actual
functor composition. This ordinary-limit conclusion does not assert
automatic derived-limit commutation for monomorphic systems.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace ModuleCat.SequentialFinsuppMonicLimits

universe u

variable {R : Type u} [CommRing R] (A : ℕᵒᵖ ⥤ ModuleCat.{u} R)

def zeroArrow (n : ℕ) : op n ⟶ op 0 := (homOfLE (Nat.zero_le n)).op
def step (n : ℕ) : op (n + 1) ⟶ op n := (homOfLE (Nat.le_succ n)).op

theorem stageZero_mono_of_bonds [∀ n : ℕ, Mono (A.map (step n))] (n : ℕ) :
    Mono (A.map (zeroArrow n)) := by
  induction n with
  | zero =>
    have h : zeroArrow 0 = 𝟙 (op 0) := Subsingleton.elim _ _
    rw [h, A.map_id]
    infer_instance
  | succ n ih =>
    haveI := ih
    have h : zeroArrow (n + 1) = step n ≫ zeroArrow n := Subsingleton.elim _ _
    rw [h, A.map_comp]
    infer_instance

section StageZero

variable [∀ n : ℕ, Mono (A.map (zeroArrow n))]

/-- Monomorphy of the literal restriction to zero bounds every actual
stage support by the original stage-zero support. -/
theorem support_subset_zero (y : limit (SequentialFinsuppLimitComparison.mapped A)) (n : ℕ) :
    ((limit.π (SequentialFinsuppLimitComparison.mapped A) (op n)).hom y).support ⊆
      ((limit.π (SequentialFinsuppLimitComparison.mapped A) (op 0)).hom y).support := by
  intro i hi
  by_contra hz
  have hzero := Finsupp.notMem_support_iff.mp hz
  have hc := SequentialFinsuppLimitComparison.column_compatible A y i (zeroArrow n)
  rw [hzero] at hc
  have hinj := (ModuleCat.mono_iff_injective (A.map (zeroArrow n))).mp inferInstance
  have hx : ((limit.π (SequentialFinsuppLimitComparison.mapped A) (op n)).hom y) i = 0 :=
    hinj (hc.trans ((A.map (zeroArrow n)).hom.map_zero).symm)
  exact (Finsupp.mem_support_iff.mp hi) hx

theorem uniformSupport (y : limit (SequentialFinsuppLimitComparison.mapped A)) :
    SequentialFinsuppLimitComparison.UniformSupport A y :=
  ⟨((limit.π (SequentialFinsuppLimitComparison.mapped A) (op 0)).hom y).support,
    fun n => support_subset_zero A y (unop n)⟩

theorem comparison_surjective : Function.Surjective (SequentialFinsuppLimitComparison.comparison A).hom := by
  intro y
  obtain ⟨x, hx⟩ := (SequentialFinsuppLimitComparison.mem_range_iff_uniformSupport A y).mpr
    (uniformSupport A y)
  exact ⟨x, hx⟩

instance comparison_epi : Epi (SequentialFinsuppLimitComparison.comparison A) :=
  (ModuleCat.epi_iff_surjective _).mpr (comparison_surjective A)

instance comparison_isIso : IsIso (SequentialFinsuppLimitComparison.comparison A) := by infer_instance

def comparisonIso :
    (SequentialFinsuppCoefficient.functor R).obj (limit A) ≅
      limit (SequentialFinsuppLimitComparison.mapped A) :=
  asIso (SequentialFinsuppLimitComparison.comparison A)

end StageZero

end ModuleCat.SequentialFinsuppMonicLimits
