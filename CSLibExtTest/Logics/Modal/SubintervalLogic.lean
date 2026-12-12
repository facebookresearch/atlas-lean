/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.SubintervalLogic
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Basic

/-!
# Regression tests for the logic of subintervals

These examples use the interval logic's public semantics, including the Kripke translation.
-/

namespace Cslib.Modal.SubintervalLogic

private def first : NonemptyInterval ℕ := NonemptyInterval.pure 0
private def second : NonemptyInterval ℕ := NonemptyInterval.pure 1
private def middle : NonemptyInterval ℕ := ⟨(0, 1), by decide⟩
private def outer : NonemptyInterval ℕ := ⟨(0, 2), by decide⟩

private def onlyAt (world : NonemptyInterval ℕ) : Model ℕ Unit where
  label inner := fun _ => inner = world

private theorem not_proper_in_first (inner : NonemptyInterval ℕ) :
    ¬IsProperSubinterval inner first := by
  rw [isProperSubinterval_iff]
  rintro ⟨hLeft, hRight, hNe⟩
  apply hNe
  apply NonemptyInterval.toProd_injective
  exact Prod.ext (le_antisymm (inner.fst_le_snd.trans hRight) hLeft)
    (le_antisymm hRight (hLeft.trans inner.fst_le_snd))

-- A true atom at a singleton does not make `during` true there.
example : (onlyAt first).Satisfies first (.and (.atom ()) (.neg (.during (.atom ())))) := by
  simp only [Model.satisfies_and, Model.satisfies_atom, Model.satisfies_neg, Model.satisfies_during]
  refine ⟨rfl, ?_⟩
  rintro ⟨inner, hProper, _⟩
  exact not_proper_in_first inner hProper

private theorem during_at_middle : (onlyAt first).Satisfies middle (.during (.atom ())) := by
  rw [Model.satisfies_during]
  refine ⟨first, isProperSubinterval_iff.mpr ⟨le_rfl, by decide, ?_⟩,
    (Model.satisfies_atom _ _ _).mpr rfl⟩
  intro heq
  have h := congrArg (fun i : NonemptyInterval ℕ => i.snd) heq
  change (0 : ℕ) = 1 at h
  exact Nat.zero_ne_one h

-- A proper subinterval may also share the right endpoint.
example : (onlyAt second).Satisfies middle (.during (.atom ())) := by
  rw [Model.satisfies_during]
  refine ⟨second, isProperSubinterval_iff.mpr ⟨by decide, le_rfl, ?_⟩,
    (Model.satisfies_atom _ _ _).mpr rfl⟩
  intro heq
  have h := congrArg (fun i : NonemptyInterval ℕ => i.fst) heq
  change (1 : ℕ) = 0 at h
  exact Nat.one_ne_zero h

-- A label on the current interval alone cannot witness `during`.
example : (onlyAt outer).Satisfies outer (.atom ()) ∧
    ¬(onlyAt outer).Satisfies outer (.during (.atom ())) := by
  simp only [Model.satisfies_during, Model.satisfies_atom]
  refine ⟨rfl, ?_⟩
  rintro ⟨inner, hProper, hLabel⟩
  exact (isProperSubinterval_iff.mp hProper).2.2 hLabel

private theorem nested_during : (onlyAt first).Satisfies outer (.during (.during (.atom ()))) := by
  rw [Model.satisfies_during]
  refine ⟨middle, isProperSubinterval_iff.mpr ⟨le_rfl, by decide, ?_⟩, during_at_middle⟩
  intro heq
  have h := congrArg (fun i : NonemptyInterval ℕ => i.snd) heq
  change (1 : ℕ) = 2 at h
  omega

example : ((onlyAt first).toKripke ⟨outer⟩).Satisfies outer
    (Formula.during (.during (.atom ()))).toModal :=
  ((onlyAt first).satisfies_iff_toKripke ⟨outer⟩ outer _).mp nested_during

private theorem nat_discrete : IsDiscrete ℕ := by
  intro a b hab
  refine ⟨⟨a + 1, ?_⟩, ⟨b - 1, ?_⟩⟩
  · refine ⟨by omega, ?_⟩
    intro c hac hca
    omega
  · refine ⟨by omega, ?_⟩
    intro c hbc hcb
    omega

-- Between `0` and any proposed immediate successor lies another rational.
example : ¬IsDiscrete ℚ := by
  intro h
  obtain ⟨⟨next, hCover⟩, _⟩ := h (show (0 : ℚ) < 1 from zero_lt_one)
  obtain ⟨mid, hLeft, hRight⟩ := exists_between hCover.1
  exact hCover.2 hLeft hRight

example : SatisfiableIn (fun (D : Type) order => @IsDiscrete D order) (.during (.atom ())) :=
  ⟨ℕ, inferInstance, nat_discrete, onlyAt first, middle, during_at_middle⟩

example : ¬SatisfiableIn (fun (_ : Type) _ => False) (.atom ()) := by
  rintro ⟨_, _, hOrder, _⟩
  exact hOrder

end Cslib.Modal.SubintervalLogic
