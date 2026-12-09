/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logic.ClockRegions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete clock regions

Tests in `CSLibExtTest.Logic.ClockRegions` exercise `Cslib.Timed.clockRegions`
with three clocks, positive greatest occurring constants, Boolean constraints,
bounded integer and fractional values, and values above their ceilings.
-/

@[expose] public section

namespace CSLibExtTest.Logic.ClockRegions

open Cslib.Timed

private def ceilings (x : Fin 3) : ℕ := x.val + 2

private def guard (x : Fin 3) : ClockConstraint (Fin 3) :=
  .and (.le x (ceilings x)) (.or (.lt x 1) (.not (.eq x 0)))

private def constraints : Set (ClockConstraint (Fin 3)) := Set.range guard

private theorem occurrence {x y : Fin 3} {k : ℤ} :
    (guard y).constantOccurs x k ↔
      x = y ∧ (k = (ceilings y : ℤ) ∨ k = 1 ∨ k = 0) := by
  simp only [guard, ClockConstraint.constantOccurs, ClockConstraint.eq,
    ClockConstraint.ge]
  tauto

private theorem constants_nonnegative :
    ∀ g ∈ constraints, ∀ x k, g.constantOccurs x k → 0 ≤ k := by
  rintro g ⟨y, rfl⟩ x k hk
  rcases occurrence.mp hk with ⟨rfl, hk | hk | hk⟩ <;> rw [hk] <;> positivity

private theorem greatest_constants (x : Fin 3) :
    IsGreatest {k : ℤ | ∃ g ∈ constraints, g.constantOccurs x k} (ceilings x : ℤ) := by
  constructor
  · exact ⟨guard x, ⟨x, rfl⟩, occurrence.mpr ⟨rfl, Or.inl rfl⟩⟩
  · rintro k ⟨g, ⟨y, rfl⟩, hk⟩
    rcases occurrence.mp hk with ⟨rfl, hk | hk | hk⟩ <;> rw [hk] <;>
      simp [ceilings] <;> omega

private noncomputable def valuation (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) : ClockInterp (Fin 3) :=
  ⟨![a, b, d], by intro x; fin_cases x <;> simp [ha, hb, hd]⟩

private noncomputable def v : ClockInterp (Fin 3) :=
  valuation 1 (3 / 2) 5 (by norm_num) (by norm_num) (by norm_num)

private noncomputable def w : ClockInterp (Fin 3) :=
  valuation 1 (7 / 4) (19 / 2) (by norm_num) (by norm_num) (by norm_num)

private theorem integer_fractional_above : regionEquiv ceilings v w := by
  apply (clockRegions constraints ceilings constants_nonnegative greatest_constants).1 v w |>.mpr
  constructor
  · intro x
    fin_cases x <;> norm_num [v, w, valuation, ceilings, Int.fract]
  · constructor
    · intro x y hx hy
      fin_cases x <;> fin_cases y <;>
        norm_num [v, w, valuation, ceilings] at hx <;>
        norm_num [v, w, valuation, ceilings] at hy <;>
        norm_num [v, w, valuation, Int.fract]
    · intro x hx
      fin_cases x <;> norm_num [v, w, valuation, ceilings] at hx <;>
        norm_num [v, w, valuation, Int.fract]

private theorem equal_fractional_parts :
    regionEquiv ceilings
      (valuation (1 / 4) (5 / 4) 5 (by norm_num) (by norm_num) (by norm_num))
      (valuation (1 / 2) (3 / 2) (19 / 2) (by norm_num) (by norm_num) (by norm_num)) := by
  apply (clockRegions constraints ceilings constants_nonnegative greatest_constants).1 _ _ |>.mpr
  constructor
  · intro x
    fin_cases x <;> norm_num [valuation, ceilings, Int.fract]
  · constructor
    · intro x y hx hy
      fin_cases x <;> fin_cases y <;>
        norm_num [valuation, ceilings] at hx <;>
        norm_num [valuation, ceilings] at hy <;> norm_num [valuation, Int.fract]
    · intro x hx
      fin_cases x <;> norm_num [valuation, ceilings] at hx <;> norm_num [valuation, Int.fract]

private theorem strict_fractional_order :
    regionEquiv ceilings
      (valuation (1 / 4) (3 / 2) 5 (by norm_num) (by norm_num) (by norm_num))
      (valuation (1 / 2) (7 / 4) (19 / 2) (by norm_num) (by norm_num) (by norm_num)) := by
  apply (clockRegions constraints ceilings constants_nonnegative greatest_constants).1 _ _ |>.mpr
  constructor
  · intro x
    fin_cases x <;> norm_num [valuation, ceilings, Int.fract]
  · constructor
    · intro x y hx hy
      fin_cases x <;> fin_cases y <;>
        norm_num [valuation, ceilings] at hx <;>
        norm_num [valuation, ceilings] at hy <;> norm_num [valuation, Int.fract]
    · intro x hx
      fin_cases x <;> norm_num [valuation, ceilings] at hx <;> norm_num [valuation, Int.fract]

example : Equivalence (regionEquiv ceilings) :=
  (clockRegions constraints ceilings constants_nonnegative greatest_constants).2.1

example : (Quotient.mk (regionSetoid (Fin 3) ceilings) v : Region (Fin 3) ceilings) =
    Quotient.mk (regionSetoid (Fin 3) ceilings) w :=
  ((clockRegions constraints ceilings constants_nonnegative greatest_constants).2.2.1 v w).mpr
    integer_fractional_above

example : ∀ g ∈ constraints, g.Sat v ↔ g.Sat w :=
  (clockRegions constraints ceilings constants_nonnegative greatest_constants).2.2.2.1
    v w integer_fractional_above

example : (guard 0).Sat v ∧ (guard 1).Sat v ∧ ¬(guard 2).Sat v := by
  norm_num [guard, ceilings, ClockConstraint.Sat, ClockConstraint.eq,
    ClockConstraint.ge, v, valuation]

example : Finite (Region (Fin 3) ceilings) :=
  (clockRegions constraints ceilings constants_nonnegative greatest_constants).2.2.2.2.1

example : Nat.card (Region (Fin 3) ceilings) ≤ 23040 := by
  have h := (clockRegions constraints ceilings constants_nonnegative greatest_constants).2.2.2.2.2
  norm_num [Fintype.card_fin, Fin.prod_univ_three, Nat.factorial, ceilings] at h
  exact h

example : ¬regionEquiv ceilings
    (valuation 2 (3 / 2) 5 (by norm_num) (by norm_num) (by norm_num))
    (valuation (9 / 4) (3 / 2) 5 (by norm_num) (by norm_num) (by norm_num)) := by
  intro h
  have hc :=
    (clockRegions constraints ceilings constants_nonnegative greatest_constants).1 _ _ |>.mp h
  have hx := hc.1 0
  norm_num [valuation, ceilings] at hx

example : ¬regionEquiv ceilings v
    (valuation (5 / 4) (7 / 4) 5 (by norm_num) (by norm_num) (by norm_num)) := by
  intro h
  have hc :=
    (clockRegions constraints ceilings constants_nonnegative greatest_constants).1 _ _ |>.mp h
  have hx := hc.2.2 0 (by norm_num [v, valuation, ceilings])
  norm_num [v, valuation, Int.fract] at hx

example : ¬regionEquiv ceilings
    (valuation (1 / 4) (3 / 2) 5 (by norm_num) (by norm_num) (by norm_num))
    (valuation (3 / 4) (5 / 4) 5 (by norm_num) (by norm_num) (by norm_num)) := by
  intro h
  have hc :=
    (clockRegions constraints ceilings constants_nonnegative greatest_constants).1 _ _ |>.mp h
  have hxy := hc.2.1 0 1 (by norm_num [valuation, ceilings])
    (by norm_num [valuation, ceilings])
  norm_num [valuation, Int.fract] at hxy

end CSLibExtTest.Logic.ClockRegions
