/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# A normal form for periodic reversible updates

For a finite schedule of equivalences, use the inverse of the ordered prefix composite as
the state coordinates at each phase. In these coordinates all steps within the period leave
the state unchanged. The step that wraps the phase to zero applies the entire period composite.
-/

@[expose] public section

namespace ControlTheory.PeriodicReversible

variable {X : Type*} {p : ℕ}

/-- Read a natural-number time as a phase of the positive period `p + 1`. -/
def phaseIndex (p n : ℕ) : Fin (p + 1) := ⟨n % (p + 1), Nat.mod_lt _ (Nat.zero_lt_succ p)⟩

/-- The ordered composite of the first `n` steps of the repeated schedule. -/
def prefixEquiv (step : Fin (p + 1) → X ≃ X) : ℕ → X ≃ X
  | 0 => Equiv.refl X
  | n + 1 => (prefixEquiv step n).trans (step (phaseIndex p n))

/-- The composite of one complete period, starting at phase zero. -/
def periodEquiv (step : Fin (p + 1) → X ≃ X) : X ≃ X := prefixEquiv step (p + 1)

/-- One step of the periodic system, storing only the current phase. -/
def phaseStep (step : Fin (p + 1) → X ≃ X) (s : Fin (p + 1) × X) : Fin (p + 1) × X :=
  (phaseIndex p (s.1.val + 1), step s.1 s.2)

/-- Keep the phase and undo the prefix on the state coordinate. -/
def normalize (step : Fin (p + 1) → X ≃ X) : (Fin (p + 1) × X) ≃ (Fin (p + 1) × X) where
  toFun s := (s.1, (prefixEquiv step s.1.val).symm s.2)
  invFun s := (s.1, prefixEquiv step s.1.val s.2)
  left_inv s := Prod.ext rfl ((prefixEquiv step s.1.val).apply_symm_apply s.2)
  right_inv s := Prod.ext rfl ((prefixEquiv step s.1.val).symm_apply_apply s.2)

/-- In normalized coordinates, only the wrap step changes the state. -/
def normalStep (step : Fin (p + 1) → X ≃ X) (s : Fin (p + 1) × X) : Fin (p + 1) × X :=
  (phaseIndex p (s.1.val + 1), if s.1.val < p then s.2 else periodEquiv step s.2)

private theorem prefixEquiv_succ_phase (step : Fin (p + 1) → X ≃ X) (i : Fin (p + 1)) :
    prefixEquiv step (i.val + 1) = (prefixEquiv step i.val).trans (step i) := by
  have index : phaseIndex p i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [prefixEquiv, index]

/-- The reversible phase update is conjugate to the normal form at every phase. -/
theorem normalize_phaseStep (step : Fin (p + 1) → X ≃ X) (s : Fin (p + 1) × X) :
    normalize step (phaseStep step s) = normalStep step (normalize step s) := by
  obtain ⟨i, x⟩ := s
  refine Prod.ext ?_ ?_
  · rfl
  change (prefixEquiv step (phaseIndex p (i.val + 1)).val).symm (step i x) =
    if i.val < p then (prefixEquiv step i.val).symm x
    else periodEquiv step ((prefixEquiv step i.val).symm x)
  by_cases h : i.val < p
  · have next : (phaseIndex p (i.val + 1)).val = i.val + 1 :=
      Nat.mod_eq_of_lt (Nat.succ_lt_succ h)
    rw [ite_eq_left h, next, prefixEquiv_succ_phase]
    change (prefixEquiv step i.val).symm ((step i).symm (step i x)) = _
    rw [Equiv.symm_apply_apply]
  · have last : i.val = p := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt h)
    have wrap : (phaseIndex p (i.val + 1)).val = 0 := by
      change (i.val + 1) % (p + 1) = 0
      rw [last, Nat.mod_self]
    have period : periodEquiv step = (prefixEquiv step i.val).trans (step i) :=
      (congrArg (fun n => prefixEquiv step (n + 1)) last.symm).trans (prefixEquiv_succ_phase step i)
    rw [ite_eq_right h, wrap, period]
    change step i x = step i (prefixEquiv step i.val ((prefixEquiv step i.val).symm x))
    rw [Equiv.apply_symm_apply]

/-- Decoding a normal-form step recovers the original step, at any initial phase. -/
theorem denormalize_normalStep (step : Fin (p + 1) → X ≃ X) (s : Fin (p + 1) × X) :
    (normalize step).symm (normalStep step s) = phaseStep step ((normalize step).symm s) := by
  apply (normalize step).injective
  rw [Equiv.apply_symm_apply, normalize_phaseStep, Equiv.apply_symm_apply]

end ControlTheory.PeriodicReversible
