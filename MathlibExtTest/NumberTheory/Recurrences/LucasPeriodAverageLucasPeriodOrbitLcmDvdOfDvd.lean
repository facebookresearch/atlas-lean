/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodOrbitLcmDvdOfDvd

/-! # Tests for divisibility and multiplicativity of the orbit lcm -/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodOrbitLcmDvdOfDvd

open MetaMathlibExt (fibonacciLucasParams LucasPeriodOrbitCloses lucasPeriodOrbitLcm
  lucasU lucasUPeriod lucasUPeriod_dvd_iff lucasPeriodOrbitLcm_dvd_of_dvd)

/-- The Fibonacci period modulo `2` is `3`. -/
private theorem fib_lucasUPeriod_two : lucasUPeriod fibonacciLucasParams 2 = 3 := by
  have hdiv : lucasUPeriod fibonacciLucasParams 2 ∣ 3 :=
    (lucasUPeriod_dvd_iff _ 2 3).mpr ⟨by decide, by decide⟩
  have hex1 : lucasUPeriod fibonacciLucasParams 2 ≠ 1 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 2 1).mp (by rw [hcon])
    have hneg : ¬ (((2 : ℤ) ∣ lucasU fibonacciLucasParams 1) ∧
        ((2 : ℤ) ∣ lucasU fibonacciLucasParams (1 + 1) - 1)) := by decide
    exact hneg hP
  have hmem : lucasUPeriod fibonacciLucasParams 2 ∈ Nat.divisors 3 :=
    Nat.mem_divisors.mpr ⟨hdiv, by decide⟩
  rw [show Nat.divisors 3 = {1, 3} from by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact absurd h hex1
  · exact h

/-- The Fibonacci period modulo `3` is `8`. -/
private theorem fib_lucasUPeriod_three : lucasUPeriod fibonacciLucasParams 3 = 8 := by
  have hdiv : lucasUPeriod fibonacciLucasParams 3 ∣ 8 :=
    (lucasUPeriod_dvd_iff _ 3 8).mpr ⟨by decide, by decide⟩
  have hex1 : lucasUPeriod fibonacciLucasParams 3 ≠ 1 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 3 1).mp (by rw [hcon])
    have hneg : ¬ (((3 : ℤ) ∣ lucasU fibonacciLucasParams 1) ∧
        ((3 : ℤ) ∣ lucasU fibonacciLucasParams (1 + 1) - 1)) := by decide
    exact hneg hP
  have hex2 : lucasUPeriod fibonacciLucasParams 3 ≠ 2 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 3 2).mp (by rw [hcon])
    have hneg : ¬ (((3 : ℤ) ∣ lucasU fibonacciLucasParams 2) ∧
        ((3 : ℤ) ∣ lucasU fibonacciLucasParams (2 + 1) - 1)) := by decide
    exact hneg hP
  have hex4 : lucasUPeriod fibonacciLucasParams 3 ≠ 4 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 3 4).mp (by rw [hcon])
    have hneg : ¬ (((3 : ℤ) ∣ lucasU fibonacciLucasParams 4) ∧
        ((3 : ℤ) ∣ lucasU fibonacciLucasParams (4 + 1) - 1)) := by decide
    exact hneg hP
  have hmem : lucasUPeriod fibonacciLucasParams 3 ∈ Nat.divisors 8 :=
    Nat.mem_divisors.mpr ⟨hdiv, by decide⟩
  rw [show Nat.divisors 8 = {1, 2, 4, 8} from by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact absurd h hex1
  · exact absurd h hex2
  · exact absurd h hex4
  · exact h

/-- The Fibonacci period modulo `6` is `24`. -/
private theorem fib_lucasUPeriod_six : lucasUPeriod fibonacciLucasParams 6 = 24 := by
  have hdiv : lucasUPeriod fibonacciLucasParams 6 ∣ 24 :=
    (lucasUPeriod_dvd_iff _ 6 24).mpr ⟨by decide, by decide⟩
  have hex1 : lucasUPeriod fibonacciLucasParams 6 ≠ 1 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 6 1).mp (by rw [hcon])
    have hneg : ¬ (((6 : ℤ) ∣ lucasU fibonacciLucasParams 1) ∧
        ((6 : ℤ) ∣ lucasU fibonacciLucasParams (1 + 1) - 1)) := by decide
    exact hneg hP
  have hex2 : lucasUPeriod fibonacciLucasParams 6 ≠ 2 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 6 2).mp (by rw [hcon])
    have hneg : ¬ (((6 : ℤ) ∣ lucasU fibonacciLucasParams 2) ∧
        ((6 : ℤ) ∣ lucasU fibonacciLucasParams (2 + 1) - 1)) := by decide
    exact hneg hP
  have hex3 : lucasUPeriod fibonacciLucasParams 6 ≠ 3 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 6 3).mp (by rw [hcon])
    have hneg : ¬ (((6 : ℤ) ∣ lucasU fibonacciLucasParams 3) ∧
        ((6 : ℤ) ∣ lucasU fibonacciLucasParams (3 + 1) - 1)) := by decide
    exact hneg hP
  have hex4 : lucasUPeriod fibonacciLucasParams 6 ≠ 4 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 6 4).mp (by rw [hcon])
    have hneg : ¬ (((6 : ℤ) ∣ lucasU fibonacciLucasParams 4) ∧
        ((6 : ℤ) ∣ lucasU fibonacciLucasParams (4 + 1) - 1)) := by decide
    exact hneg hP
  have hex6 : lucasUPeriod fibonacciLucasParams 6 ≠ 6 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 6 6).mp (by rw [hcon])
    have hneg : ¬ (((6 : ℤ) ∣ lucasU fibonacciLucasParams 6) ∧
        ((6 : ℤ) ∣ lucasU fibonacciLucasParams (6 + 1) - 1)) := by decide
    exact hneg hP
  have hex8 : lucasUPeriod fibonacciLucasParams 6 ≠ 8 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 6 8).mp (by rw [hcon])
    have hneg : ¬ (((6 : ℤ) ∣ lucasU fibonacciLucasParams 8) ∧
        ((6 : ℤ) ∣ lucasU fibonacciLucasParams (8 + 1) - 1)) := by decide
    exact hneg hP
  have hex12 : lucasUPeriod fibonacciLucasParams 6 ≠ 12 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 6 12).mp (by rw [hcon])
    have hneg : ¬ (((6 : ℤ) ∣ lucasU fibonacciLucasParams 12) ∧
        ((6 : ℤ) ∣ lucasU fibonacciLucasParams (12 + 1) - 1)) := by decide
    exact hneg hP
  have hmem : lucasUPeriod fibonacciLucasParams 6 ∈ Nat.divisors 24 :=
    Nat.mem_divisors.mpr ⟨hdiv, by decide⟩
  rw [show Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} from by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · exact absurd h hex1
  · exact absurd h hex2
  · exact absurd h hex3
  · exact absurd h hex4
  · exact absurd h hex6
  · exact absurd h hex8
  · exact absurd h hex12
  · exact h

/-- The Fibonacci period modulo `8` is `12`. -/
private theorem fib_lucasUPeriod_eight : lucasUPeriod fibonacciLucasParams 8 = 12 := by
  have hdiv : lucasUPeriod fibonacciLucasParams 8 ∣ 12 :=
    (lucasUPeriod_dvd_iff _ 8 12).mpr ⟨by decide, by decide⟩
  have hex1 : lucasUPeriod fibonacciLucasParams 8 ≠ 1 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 8 1).mp (by rw [hcon])
    have hneg : ¬ (((8 : ℤ) ∣ lucasU fibonacciLucasParams 1) ∧
        ((8 : ℤ) ∣ lucasU fibonacciLucasParams (1 + 1) - 1)) := by decide
    exact hneg hP
  have hex2 : lucasUPeriod fibonacciLucasParams 8 ≠ 2 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 8 2).mp (by rw [hcon])
    have hneg : ¬ (((8 : ℤ) ∣ lucasU fibonacciLucasParams 2) ∧
        ((8 : ℤ) ∣ lucasU fibonacciLucasParams (2 + 1) - 1)) := by decide
    exact hneg hP
  have hex3 : lucasUPeriod fibonacciLucasParams 8 ≠ 3 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 8 3).mp (by rw [hcon])
    have hneg : ¬ (((8 : ℤ) ∣ lucasU fibonacciLucasParams 3) ∧
        ((8 : ℤ) ∣ lucasU fibonacciLucasParams (3 + 1) - 1)) := by decide
    exact hneg hP
  have hex4 : lucasUPeriod fibonacciLucasParams 8 ≠ 4 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 8 4).mp (by rw [hcon])
    have hneg : ¬ (((8 : ℤ) ∣ lucasU fibonacciLucasParams 4) ∧
        ((8 : ℤ) ∣ lucasU fibonacciLucasParams (4 + 1) - 1)) := by decide
    exact hneg hP
  have hex6 : lucasUPeriod fibonacciLucasParams 8 ≠ 6 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 8 6).mp (by rw [hcon])
    have hneg : ¬ (((8 : ℤ) ∣ lucasU fibonacciLucasParams 6) ∧
        ((8 : ℤ) ∣ lucasU fibonacciLucasParams (6 + 1) - 1)) := by decide
    exact hneg hP
  have hmem : lucasUPeriod fibonacciLucasParams 8 ∈ Nat.divisors 12 :=
    Nat.mem_divisors.mpr ⟨hdiv, by decide⟩
  rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} from by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h
  · exact absurd h hex1
  · exact absurd h hex2
  · exact absurd h hex3
  · exact absurd h hex4
  · exact absurd h hex6
  · exact h

/-- The Fibonacci period modulo `12` is `24`. -/
private theorem fib_lucasUPeriod_twelve : lucasUPeriod fibonacciLucasParams 12 = 24 := by
  have hdiv : lucasUPeriod fibonacciLucasParams 12 ∣ 24 :=
    (lucasUPeriod_dvd_iff _ 12 24).mpr ⟨by decide, by decide⟩
  have hex1 : lucasUPeriod fibonacciLucasParams 12 ≠ 1 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 12 1).mp (by rw [hcon])
    have hneg : ¬ (((12 : ℤ) ∣ lucasU fibonacciLucasParams 1) ∧
        ((12 : ℤ) ∣ lucasU fibonacciLucasParams (1 + 1) - 1)) := by decide
    exact hneg hP
  have hex2 : lucasUPeriod fibonacciLucasParams 12 ≠ 2 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 12 2).mp (by rw [hcon])
    have hneg : ¬ (((12 : ℤ) ∣ lucasU fibonacciLucasParams 2) ∧
        ((12 : ℤ) ∣ lucasU fibonacciLucasParams (2 + 1) - 1)) := by decide
    exact hneg hP
  have hex3 : lucasUPeriod fibonacciLucasParams 12 ≠ 3 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 12 3).mp (by rw [hcon])
    have hneg : ¬ (((12 : ℤ) ∣ lucasU fibonacciLucasParams 3) ∧
        ((12 : ℤ) ∣ lucasU fibonacciLucasParams (3 + 1) - 1)) := by decide
    exact hneg hP
  have hex4 : lucasUPeriod fibonacciLucasParams 12 ≠ 4 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 12 4).mp (by rw [hcon])
    have hneg : ¬ (((12 : ℤ) ∣ lucasU fibonacciLucasParams 4) ∧
        ((12 : ℤ) ∣ lucasU fibonacciLucasParams (4 + 1) - 1)) := by decide
    exact hneg hP
  have hex6 : lucasUPeriod fibonacciLucasParams 12 ≠ 6 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 12 6).mp (by rw [hcon])
    have hneg : ¬ (((12 : ℤ) ∣ lucasU fibonacciLucasParams 6) ∧
        ((12 : ℤ) ∣ lucasU fibonacciLucasParams (6 + 1) - 1)) := by decide
    exact hneg hP
  have hex8 : lucasUPeriod fibonacciLucasParams 12 ≠ 8 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 12 8).mp (by rw [hcon])
    have hneg : ¬ (((12 : ℤ) ∣ lucasU fibonacciLucasParams 8) ∧
        ((12 : ℤ) ∣ lucasU fibonacciLucasParams (8 + 1) - 1)) := by decide
    exact hneg hP
  have hex12 : lucasUPeriod fibonacciLucasParams 12 ≠ 12 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 12 12).mp (by rw [hcon])
    have hneg : ¬ (((12 : ℤ) ∣ lucasU fibonacciLucasParams 12) ∧
        ((12 : ℤ) ∣ lucasU fibonacciLucasParams (12 + 1) - 1)) := by decide
    exact hneg hP
  have hmem : lucasUPeriod fibonacciLucasParams 12 ∈ Nat.divisors 24 :=
    Nat.mem_divisors.mpr ⟨hdiv, by decide⟩
  rw [show Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} from by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · exact absurd h hex1
  · exact absurd h hex2
  · exact absurd h hex3
  · exact absurd h hex4
  · exact absurd h hex6
  · exact absurd h hex8
  · exact absurd h hex12
  · exact h

/-- The Fibonacci period modulo `24` is `24`. -/
private theorem fib_lucasUPeriod_twentyfour :
    lucasUPeriod fibonacciLucasParams 24 = 24 := by
  have hdiv : lucasUPeriod fibonacciLucasParams 24 ∣ 24 :=
    (lucasUPeriod_dvd_iff _ 24 24).mpr ⟨by decide, by decide⟩
  have hex1 : lucasUPeriod fibonacciLucasParams 24 ≠ 1 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 24 1).mp (by rw [hcon])
    have hneg : ¬ (((24 : ℤ) ∣ lucasU fibonacciLucasParams 1) ∧
        ((24 : ℤ) ∣ lucasU fibonacciLucasParams (1 + 1) - 1)) := by decide
    exact hneg hP
  have hex2 : lucasUPeriod fibonacciLucasParams 24 ≠ 2 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 24 2).mp (by rw [hcon])
    have hneg : ¬ (((24 : ℤ) ∣ lucasU fibonacciLucasParams 2) ∧
        ((24 : ℤ) ∣ lucasU fibonacciLucasParams (2 + 1) - 1)) := by decide
    exact hneg hP
  have hex3 : lucasUPeriod fibonacciLucasParams 24 ≠ 3 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 24 3).mp (by rw [hcon])
    have hneg : ¬ (((24 : ℤ) ∣ lucasU fibonacciLucasParams 3) ∧
        ((24 : ℤ) ∣ lucasU fibonacciLucasParams (3 + 1) - 1)) := by decide
    exact hneg hP
  have hex4 : lucasUPeriod fibonacciLucasParams 24 ≠ 4 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 24 4).mp (by rw [hcon])
    have hneg : ¬ (((24 : ℤ) ∣ lucasU fibonacciLucasParams 4) ∧
        ((24 : ℤ) ∣ lucasU fibonacciLucasParams (4 + 1) - 1)) := by decide
    exact hneg hP
  have hex6 : lucasUPeriod fibonacciLucasParams 24 ≠ 6 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 24 6).mp (by rw [hcon])
    have hneg : ¬ (((24 : ℤ) ∣ lucasU fibonacciLucasParams 6) ∧
        ((24 : ℤ) ∣ lucasU fibonacciLucasParams (6 + 1) - 1)) := by decide
    exact hneg hP
  have hex8 : lucasUPeriod fibonacciLucasParams 24 ≠ 8 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 24 8).mp (by rw [hcon])
    have hneg : ¬ (((24 : ℤ) ∣ lucasU fibonacciLucasParams 8) ∧
        ((24 : ℤ) ∣ lucasU fibonacciLucasParams (8 + 1) - 1)) := by decide
    exact hneg hP
  have hex12 : lucasUPeriod fibonacciLucasParams 24 ≠ 12 := by
    intro hcon
    have hP := (lucasUPeriod_dvd_iff _ 24 12).mp (by rw [hcon])
    have hneg : ¬ (((24 : ℤ) ∣ lucasU fibonacciLucasParams 12) ∧
        ((24 : ℤ) ∣ lucasU fibonacciLucasParams (12 + 1) - 1)) := by decide
    exact hneg hP
  have hmem : lucasUPeriod fibonacciLucasParams 24 ∈ Nat.divisors 24 :=
    Nat.mem_divisors.mpr ⟨hdiv, by decide⟩
  rw [show Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} from by decide] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · exact absurd h hex1
  · exact absurd h hex2
  · exact absurd h hex3
  · exact absurd h hex4
  · exact absurd h hex6
  · exact absurd h hex8
  · exact absurd h hex12
  · exact h

/-- The Fibonacci period orbit of `2` closes: `2 → 3 → 8 → 12 → 24 → 24`. -/
private theorem fib_orbit_closes_two :
    ∃ k, LucasPeriodOrbitCloses fibonacciLucasParams 2 k := by
  have h1 : (lucasUPeriod fibonacciLucasParams)^[1] 2 = 3 := by
    rw [show (1:ℕ) = 0 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_zero_apply]
    exact fib_lucasUPeriod_two
  have h2 : (lucasUPeriod fibonacciLucasParams)^[2] 2 = 8 := by
    rw [show (2:ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', h1]
    exact fib_lucasUPeriod_three
  have h3 : (lucasUPeriod fibonacciLucasParams)^[3] 2 = 12 := by
    rw [show (3:ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', h2]
    exact fib_lucasUPeriod_eight
  have h4 : (lucasUPeriod fibonacciLucasParams)^[4] 2 = 24 := by
    rw [show (4:ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', h3]
    exact fib_lucasUPeriod_twelve
  refine ⟨4, ⟨4, le_refl 4, ?_⟩, ?_⟩
  · rw [Function.iterate_succ_apply', h4]
    exact fib_lucasUPeriod_twentyfour
  · intro i hi
    have hii : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hii with rfl | rfl | rfl | rfl | rfl
    · rw [Function.iterate_zero_apply]
      change IsCoprime ((2:ℕ):ℤ) (-1:ℤ)
      exact ⟨0, -1, by decide⟩
    · rw [h1]
      change IsCoprime ((3:ℕ):ℤ) (-1:ℤ)
      exact ⟨0, -1, by decide⟩
    · rw [h2]
      change IsCoprime ((8:ℕ):ℤ) (-1:ℤ)
      exact ⟨0, -1, by decide⟩
    · rw [h3]
      change IsCoprime ((12:ℕ):ℤ) (-1:ℤ)
      exact ⟨0, -1, by decide⟩
    · rw [h4]
      change IsCoprime ((24:ℕ):ℤ) (-1:ℤ)
      exact ⟨0, -1, by decide⟩

/-- The Fibonacci period orbit of `3` closes: `3 → 8 → 12 → 24 → 24`. -/
private theorem fib_orbit_closes_three :
    ∃ k, LucasPeriodOrbitCloses fibonacciLucasParams 3 k := by
  have h1 : (lucasUPeriod fibonacciLucasParams)^[1] 3 = 8 := by
    rw [show (1:ℕ) = 0 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_zero_apply]
    exact fib_lucasUPeriod_three
  have h2 : (lucasUPeriod fibonacciLucasParams)^[2] 3 = 12 := by
    rw [show (2:ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', h1]
    exact fib_lucasUPeriod_eight
  have h3 : (lucasUPeriod fibonacciLucasParams)^[3] 3 = 24 := by
    rw [show (3:ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', h2]
    exact fib_lucasUPeriod_twelve
  refine ⟨3, ⟨3, le_refl 3, ?_⟩, ?_⟩
  · rw [Function.iterate_succ_apply', h3]
    exact fib_lucasUPeriod_twentyfour
  · intro i hi
    have hii : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hii with rfl | rfl | rfl | rfl
    · rw [Function.iterate_zero_apply]
      change IsCoprime ((3:ℕ):ℤ) (-1:ℤ)
      exact ⟨0, -1, by decide⟩
    · rw [h1]
      change IsCoprime ((8:ℕ):ℤ) (-1:ℤ)
      exact ⟨0, -1, by decide⟩
    · rw [h2]
      change IsCoprime ((12:ℕ):ℤ) (-1:ℤ)
      exact ⟨0, -1, by decide⟩
    · rw [h3]
      change IsCoprime ((24:ℕ):ℤ) (-1:ℤ)
      exact ⟨0, -1, by decide⟩

/-- The Fibonacci period orbit of `6` closes at step `1`: `6 → 24 → 24`. -/
private theorem fib_orbit_closes_six :
    ∃ k, LucasPeriodOrbitCloses fibonacciLucasParams 6 k := by
  have h1 : (lucasUPeriod fibonacciLucasParams)^[1] 6 = 24 := by
    rw [show (1:ℕ) = 0 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_zero_apply]
    exact fib_lucasUPeriod_six
  refine ⟨1, ⟨1, le_refl 1, ?_⟩, ?_⟩
  · rw [Function.iterate_succ_apply', h1]
    exact fib_lucasUPeriod_twentyfour
  · intro i hi
    have hii : i = 0 ∨ i = 1 := by omega
    rcases hii with rfl | rfl
    · rw [Function.iterate_zero_apply]
      change IsCoprime ((6:ℕ):ℤ) (-1:ℤ)
      exact ⟨0, -1, by decide⟩
    · rw [h1]
      change IsCoprime ((24:ℕ):ℤ) (-1:ℤ)
      exact ⟨0, -1, by decide⟩

/-- `4` divides the first Fibonacci period iterate of `6`. -/
private theorem fib_four_dvd_period_six :
    4 ∣ (lucasUPeriod fibonacciLucasParams)^[1] 6 := by
  have h1 : (lucasUPeriod fibonacciLucasParams)^[1] 6 = 24 := by
    rw [show (1:ℕ) = 0 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_zero_apply]
    exact fib_lucasUPeriod_six
  have h24 : (4:ℕ) ∣ 24 := by decide
  rwa [h1]

/-- Case (i) on `2 ∣ 6`: closing descends and the orbit lcms divide. -/
theorem orbitLcm_dvd_two_of_six :
    (∃ k, LucasPeriodOrbitCloses fibonacciLucasParams 2 k) ∧
      lucasPeriodOrbitLcm fibonacciLucasParams 2 ∣
        lucasPeriodOrbitLcm fibonacciLucasParams 6 :=
  (lucasPeriodOrbitLcm_dvd_of_dvd fibonacciLucasParams).1 2 6 (by decide)
    fib_orbit_closes_six (by decide)

/-- Case (ii) on `4 ∣ π(6)`: divisors of a period iterate close. -/
theorem orbitLcm_dvd_four_of_period_six :
    (∃ k, LucasPeriodOrbitCloses fibonacciLucasParams 4 k) ∧
      lucasPeriodOrbitLcm fibonacciLucasParams 4 ∣
        lucasPeriodOrbitLcm fibonacciLucasParams 6 :=
  (lucasPeriodOrbitLcm_dvd_of_dvd fibonacciLucasParams).2.1 6 4 1 (by decide) (by decide)
    fib_orbit_closes_six fib_four_dvd_period_six

/-- Case (iii) on `2 * 3`: the orbit lcm is multiplicative on coprime products. -/
theorem orbitLcm_mul_two_three :
    (∃ k, LucasPeriodOrbitCloses fibonacciLucasParams (2 * 3) k) ∧
      lucasPeriodOrbitLcm fibonacciLucasParams (2 * 3) =
        Nat.lcm (lucasPeriodOrbitLcm fibonacciLucasParams 2)
          (lucasPeriodOrbitLcm fibonacciLucasParams 3) :=
  (lucasPeriodOrbitLcm_dvd_of_dvd fibonacciLucasParams).2.2.1 2 3 (by decide) (by decide)
    (by decide) fib_orbit_closes_two fib_orbit_closes_three

/-- Case (iv) on `2 ^ 2`: the orbit lcm of a prime power. -/
theorem orbitLcm_prime_pow_two_two :
    (∃ k, LucasPeriodOrbitCloses fibonacciLucasParams (2 ^ 2) k) ∧
      lucasPeriodOrbitLcm fibonacciLucasParams (2 ^ 2) =
        Nat.lcm (2 ^ 2) (lucasPeriodOrbitLcm fibonacciLucasParams 2) :=
  (lucasPeriodOrbitLcm_dvd_of_dvd fibonacciLucasParams).2.2.2 2 2 (by decide) (by decide)
    fib_orbit_closes_two

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodOrbitLcmDvdOfDvd
