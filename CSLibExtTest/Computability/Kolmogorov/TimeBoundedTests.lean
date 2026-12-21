/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.TimeBounded

/-!
# Tests for time-bounded Kolmogorov complexity
-/

@[expose] public section

set_option autoImplicit false

open Cslib.Kolmogorov Cslib.Turing.MultiTapeTM

namespace CSLibExtTest.Computability.Kolmogorov.TimeBounded

/-- Even the empty output is infeasible at zero clock: the initial state has not halted. -/
example {k : ℕ} (M : Code k) (x : List Bool) : KTime M (fun _ ↦ 0) x = ⊤ := by
  apply (KTime_eq_top_iff M _ x).mpr
  rintro ⟨p, hp⟩
  change (none : Option (List Bool)) = some x at hp
  contradiction

/-- The literal printer supplies an empty program with a positive clock, giving zero cost for
both measures on the empty word. -/
example : ∃ M : Code 0, KTime M (fun n ↦ n + 1) [] = 0 ∧ Kt M [] = 0 := by
  obtain ⟨M, hM⟩ := exists_literalPrinter
  refine ⟨M, le_antisymm ?_ zero_le, le_antisymm ?_ zero_le⟩
  · simpa using KTime_le_of_evalSteps (t := fun n ↦ n + 1) (hM [])
  · have h : Nat.clog 2 1 = 0 := by decide
    simpa [h] using Kt_le_of_evalSteps (n := 1) (by decide) (hM [])

private def waitThree : Code 0 :=
  ⟨([0, 1, 2] : List ℕ).flatMap fun q ↦
    ([none, some false, some true] : List (Option Bool)).map fun b ↦
      ((q, b, Fin.elim0), ⟨1, Fin.elim0, none, if q < 2 then some (q + 1) else none⟩)⟩

/-- This machine halts with empty output after exactly three steps on every program. The empty
program is shortest, so Levin's complexity is two, not the floor of the logarithm. -/
example : Kt waitThree [] = 2 := by
  have hr : waitThree.evalSteps [] 3 = some [] := rfl
  apply le_antisymm
  · have h : Nat.clog 2 3 = 2 := by decide
    simpa [h] using Kt_le_of_evalSteps (by decide : 0 < 3) hr
  · obtain ⟨p, n, hn, hrun, heq⟩ := Kt_attained waitThree []
      ⟨[], (waitThree.computes_iff_exists_evalSteps [] []).mpr ⟨3, hr⟩⟩
    have hclock : 3 ≤ n := by
      by_contra! hlt
      have hsmall : n = 1 ∨ n = 2 := by omega
      rcases hsmall with rfl | rfl <;> cases p with
      | nil => cases hrun
      | cons b p => cases b <;> cases hrun
    rw [heq]
    have hlog := Nat.clog_mono_right 2 hclock
    change 2 ≤ Nat.clog 2 n at hlog
    exact_mod_cast (show 2 ≤ p.length + Nat.clog 2 n by omega)

/-- In the paired-input convention the actual word contains the separator and auxiliary input,
but an empty program is still charged zero bits. -/
example (y : List Bool) : ∃ M : Code 0, KTimeCond M (fun n ↦ n + 1) (false :: y) y = 0 := by
  obtain ⟨M, hM⟩ := exists_literalPrinter
  have hr : M.evalSteps (pairDescribe [] y) ((false :: y).length + 1) = some (false :: y) := by
    simpa [pairDescribe] using hM (false :: y)
  refine ⟨M, le_antisymm ?_ zero_le⟩
  simpa using KTimeCond_le_of_evalSteps (t := fun n ↦ n + 1) (p := []) hr

/-- The literal printer has fixed constants $a=b=1$ and $d=0$. At the empty word the clock
premise is exactly $1\le t(0)$, and the length bound uses the same value $d=0$. -/
example : ∃ M : Code 0, HasLinearLiteralPrograms M 1 1 0 ∧
    ∀ t : ℕ → ℕ, 1 ≤ t 0 → KTime M t [] = 0 := by
  obtain ⟨M, hM⟩ := exists_literalPrinter
  have hLiteral : HasLinearLiteralPrograms M 1 1 0 := by
    intro x
    exact ⟨x, by simp, by simpa using hM x⟩
  refine ⟨M, hLiteral, fun t h0 ↦ le_antisymm ?_ zero_le⟩
  have hClock : 1 * ([] : List Bool).length + 1 ≤ t ([] : List Bool).length := by
    simpa using h0
  simpa using KTime_le_length_add hLiteral (t := t) (x := []) hClock

end CSLibExtTest.Computability.Kolmogorov.TimeBounded
