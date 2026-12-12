/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.DecimalRepresentation

/-! # Boundary and periodicity examples for positional expansions -/

open Finset MetaMathlibExt

namespace DecimalRepresentationTest

private def halfDigits (i : ℕ) : Fin 2 := if i = 0 then 1 else 0

private lemma half_value : Real.ofDigits halfDigits = 1 / 2 := by
  rw [Real.ofDigits_eq_sum_add_ofDigits halfDigits 1]
  norm_num [Real.ofDigits, Real.ofDigitsTerm, halfDigits]

-- A terminating representation attains its truncation, so the lower error bound is not strict.
example : IsLUB (Set.range fun n ↦ ∑ i ∈ range n, Real.ofDigitsTerm halfDigits i) (1 / 2) ∧
    (∑ i ∈ range 1, Real.ofDigitsTerm halfDigits i) = Real.ofDigits halfDigits := by
  constructor
  · rw [← half_value]
    exact (ofDigits_isLUB_range_sum_and_bounds halfDigits).1
  · norm_num [half_value, Real.ofDigitsTerm, halfDigits]

-- The strict-truncation convention instead forces the first binary digit of 1/2 to be zero.
example : ∃ d : ℕ → Fin 2, Real.ofDigits d = 1 / 2 ∧ d 0 = 0 := by
  obtain ⟨d, ⟨hv, htr⟩, _⟩ := existsUnique_ofDigits_eq_and_sum_lt_and_le (b := 2) (by decide)
    (x := 1 / 2) (by norm_num [Set.mem_Ioc])
  refine ⟨d, hv, ?_⟩
  have h := (htr 1).1
  simpa [Real.ofDigitsTerm] using h

-- Denominator two pins the positive period down to one, even for terminating digits.
example : ∃ N, ∀ n ≥ N, halfDigits n = halfDigits (n + 1) := by
  obtain ⟨N, P, hp, hP, h⟩ := exists_period_le_of_ofDigits_eq_div halfDigits
    (p := 1) (q := 2) (by decide) (by norm_num [half_value])
  have : P = 1 := by omega
  simpa [this] using (show ∃ N, ∀ n ≥ N, halfDigits n = halfDigits (n + P) from ⟨N, h⟩)

-- A nonterminating binary expansion: the digits obtained from the floor construction for 1/3.
example : IsEventuallyPeriodic (Real.digits (1 / 3) 2) := by
  apply isEventuallyPeriodic_of_ofDigits_eq_ratCast _ (r := (1 / 3 : ℚ))
  simpa using Real.ofDigits_digits (b := 2) (x := 1 / 3) (by decide) (by norm_num [Set.mem_Ico])

private def alternating (n : ℕ) : Fin 2 := if Even n then 1 else 0

example : ∃ q : ℚ, Real.ofDigits alternating = q := by
  apply exists_ofDigits_eq_ratCast_of_isEventuallyPeriodic alternating
  refine IsEventuallyPeriodic.of_witness (n₀ := 0) (p := 2) (by decide) ?_
  intro n _
  simp [alternating, Nat.even_add]

open Classical in
private noncomputable def triangular (n : ℕ) : Fin 10 :=
  if ∃ k : ℕ, 2 * (n + 1) = k * (k + 1) then 1 else 0

example : Irrational (Real.ofDigits triangular) := by
  classical
  exact irrational_ofDigits_triangular triangular (fun _ ↦ rfl)

end DecimalRepresentationTest
