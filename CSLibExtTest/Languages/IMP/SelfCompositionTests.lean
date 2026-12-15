/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.SelfComposition

/-! # Regressions for the two self-composition reductions -/

set_option autoImplicit false

namespace Cslib.IMP.SelfCompositionTests

open Cslib.Temporal

-- The constant trace of `true` pairs with itself in the `2`-product of its singleton system.
example : (ωSequence.const (fun _ => true : Fin 2 → Bool)) ∈
    kProduct 2 (⟨{ωSequence.const true}⟩ : ωLanguage Bool) :=
  fun _ => rfl

-- The `0`-product holds the one trace over `Fin 0 → α`, even for the empty system.
example (t : ωSequence (Fin 0 → Bool)) : t ∈ kProduct 0 (⊥ : ωLanguage Bool) :=
  fun i => i.elim0

-- The empty hyperproperty is `1`-safety, through the empty observation.
private theorem isKSafety_one_empty : IsKSafety 1 (∅ : Set (ωLanguage Bool)) :=
  isKSafety_iff.mpr fun _ _ => ⟨∅, by simp, by simp, fun _ _ => id⟩

-- Without nonemptiness the first reduction fails: the empty system is outside the empty
-- hyperproperty, while its `1`-product is empty and so lies in every trace property.
example : ¬ ∃ Khat : ωLanguage (Fin 1 → Bool), Khat.IsSafety ∧
    ((⊥ : ωLanguage Bool) ∈ (∅ : Set (ωLanguage Bool)) ↔ kProduct 1 ⊥ ≤ Khat) := by
  rintro ⟨Khat, -, h⟩
  exact Set.notMem_empty _ (h.mpr fun t ht => absurd (ht 0) (ωLanguage.notMem_bot _))

-- At `k = 2`, any `2`-safety hyperproperty of a nonempty system reduces to a safety property of
-- its `2`-product.
example (S : ωLanguage Bool) (hS : ∃ t, t ∈ S) (K : Set (ωLanguage Bool))
    (hK : IsKSafety 2 K) : ∃ Khat : ωLanguage (Fin 2 → Bool), Khat.IsSafety ∧
      (S ∈ K ↔ kProduct 2 S ≤ Khat) :=
  selfComposition_reduces_twoSafety.{0}.1 2 S hS K hK

-- Setting the low variable `x₀` to a constant is noninterferent: equal low inputs give equal
-- low outputs, so the self-composed Hoare triple holds.
private def setLow : Cmd := .assign 0 (.const 5)

example : Valid (fun u => ∃ s₀ s₁, s₀ 0 = s₁ 0 ∧ pairStates s₀ s₁ = u) setLow.twoRunProduct
    (fun v => ∃ t₀ t₁, t₀ 0 = t₁ 0 ∧ pairStates t₀ t₁ = v) := by
  refine (forall_bigStep_iff_valid_twoRunProduct setLow _ _).mp fun s₀ s₁ t₀ t₁ _ h₀ h₁ => ?_
  rw [setLow, BigStep.assign_iff] at h₀ h₁
  simp [h₀, h₁, AExp.eval]

-- Copying the high variable `x₁` into the low variable `x₀` leaks it: the self-composed Hoare
-- triple fails, from two inputs that differ only in `x₁`.
private def leak : Cmd := .assign 0 (.var 1)

example : ¬ Valid (fun u => ∃ s₀ s₁, s₀ 0 = s₁ 0 ∧ pairStates s₀ s₁ = u) leak.twoRunProduct
    (fun v => ∃ t₀ t₁, t₀ 0 = t₁ 0 ∧ pairStates t₀ t₁ = v) := by
  rw [← forall_bigStep_iff_valid_twoRunProduct leak _ _]
  intro h
  have := h (fun _ => 0) (fun i => if i = 1 then 1 else 0)
    (Function.update (fun _ => 0) 0 0) (Function.update (fun i => if i = 1 then 1 else 0) 0 1)
    rfl (by rw [leak, BigStep.assign_iff]; rfl) (by rw [leak, BigStep.assign_iff]; rfl)
  simp at this

end Cslib.IMP.SelfCompositionTests
