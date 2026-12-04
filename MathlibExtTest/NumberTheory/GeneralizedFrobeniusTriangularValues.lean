/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GeneralizedFrobeniusTriangularValues

/-! # Tests for `MathlibExt.NumberTheory.GeneralizedFrobeniusTriangularValues` -/

namespace MathlibExtTest.NumberTheory.GeneralizedFrobeniusTriangularValues

open MetaMathlibExt

-- Positive tests for `isGenFrobeniusNumber_triangularTriple`:

-- Boundary odd case `n = 1, s = 0` (`δ = 1`, `q = 3`, `c = 0`, `g = -1`).
example : IsGenFrobeniusNumber (triangularTriple 1) 0 (-1) := by
  obtain ⟨g, hg, eq⟩ := isGenFrobeniusNumber_triangularTriple 1 0 (by decide +kernel)
  have hsq : Nat.sqrt 0 = 0 := by decide +kernel
  have hδ : (Nat.sqrt 0 : ℤ) * Nat.sqrt 0 + Nat.sqrt 0 ≤ (0 : ℕ) := by decide +kernel
  have hev : ¬ Even 1 := by decide
  simp only [hδ, hev, ite_true, ite_false] at eq
  rw [hsq] at eq
  norm_num at eq
  have hg1 : g = -1 := by omega
  simpa only [hg1] using hg

-- Even case with `δ = 1`: `n = 2, s = 0` gives `g = 17` for `(3, 6, 10)`.
example : IsGenFrobeniusNumber (triangularTriple 2) 0 17 := by
  obtain ⟨g, hg, eq⟩ := isGenFrobeniusNumber_triangularTriple 2 0 (by decide +kernel)
  have hsq : Nat.sqrt 0 = 0 := by decide +kernel
  have hδ : (Nat.sqrt 0 : ℤ) * Nat.sqrt 0 + Nat.sqrt 0 ≤ (0 : ℕ) := by decide +kernel
  have hev : Even 2 := by decide
  simp only [hδ, hev, ite_true, ite_false] at eq
  rw [hsq] at eq
  norm_num at eq
  have hg1 : g = 17 := by omega
  simpa only [hg1] using hg

-- Even case with `δ = 0`: `n = 6, s = 1` gives `4(g + 1) = 7 * 8 * (4 * 6) = 1344`, so `g = 335`.
example : IsGenFrobeniusNumber (triangularTriple 6) 1 335 := by
  obtain ⟨g, hg, eq⟩ := isGenFrobeniusNumber_triangularTriple 6 1 (by decide +kernel)
  have hsq : Nat.sqrt 1 = 1 := by decide +kernel
  have hδ : ¬ ((Nat.sqrt 1 : ℤ) * Nat.sqrt 1 + Nat.sqrt 1 ≤ (1 : ℕ)) := by decide +kernel
  have hev : Even 6 := by decide
  simp only [hδ, hev, ite_true, ite_false] at eq
  rw [hsq] at eq
  norm_num at eq
  have hg1 : g = 335 := by omega
  simpa only [hg1] using hg

-- Odd case with `δ = 1, c = 1`: `n = 5, s = 3` gives `g = 293` for `(15, 21, 28)`.
example : IsGenFrobeniusNumber (triangularTriple 5) 3 293 := by
  obtain ⟨g, hg, eq⟩ := isGenFrobeniusNumber_triangularTriple 5 3 (by decide +kernel)
  have hsq : Nat.sqrt 3 = 1 := by decide +kernel
  have hδ : (Nat.sqrt 3 : ℤ) * Nat.sqrt 3 + Nat.sqrt 3 ≤ (3 : ℕ) := by decide +kernel
  have hev : ¬ Even 5 := by decide
  simp only [hδ, hev, ite_true, ite_false] at eq
  rw [hsq] at eq
  norm_num at eq
  have hg1 : g = 293 := by omega
  simpa only [hg1] using hg

-- Positive tests for `isGenFrobeniusNumber_triangularTriple_succ_sub`:

-- Case (i): `s + 1 = 3` is neither `k^2` nor `k(k + 1)`; `4(g' - g) = 6 * (8 * 9) = 432`.
example : ∃ g g' : ℤ,
    IsGenFrobeniusNumber (triangularTriple 7) 2 g ∧
      IsGenFrobeniusNumber (triangularTriple 7) 3 g' ∧
      4 * (g' - g) = 432 := by
  obtain ⟨g, hg, _⟩ := isGenFrobeniusNumber_triangularTriple 7 2 (by decide +kernel)
  obtain ⟨g', hg', _⟩ := isGenFrobeniusNumber_triangularTriple 7 3 (by decide +kernel)
  have hsub := (isGenFrobeniusNumber_triangularTriple_succ_sub 7 2
    (by decide +kernel) g g' hg hg').1
  have h3 : ∀ k : ℕ, 1 ≤ k → 2 + 1 ≠ k * k ∧ 2 + 1 ≠ k * (k + 1) := by
    intro k hk
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · obtain rfl : k = 1 := by omega
      decide
    · have h1 : 2 * 2 ≤ k * k := Nat.mul_le_mul hge hge
      have h2 : 2 * 3 ≤ k * (k + 1) := Nat.mul_le_mul hge (by omega)
      omega
  refine ⟨g, g', hg, hg', ?_⟩
  have h := hsub h3
  norm_num at h
  exact h

-- Case (ii): even `n = 8`, `s + 1 = 2 = 1 * 2` gives `4(g' - g) = (8 - 6 + 6) * 90 = 720`.
example : ∃ g g' : ℤ,
    IsGenFrobeniusNumber (triangularTriple 8) 1 g ∧
      IsGenFrobeniusNumber (triangularTriple 8) 2 g' ∧
      4 * (g' - g) = 720 := by
  obtain ⟨g, hg, _⟩ := isGenFrobeniusNumber_triangularTriple 8 1 (by decide +kernel)
  obtain ⟨g', hg', _⟩ := isGenFrobeniusNumber_triangularTriple 8 2 (by decide +kernel)
  have hsub := (isGenFrobeniusNumber_triangularTriple_succ_sub 8 1
    (by decide +kernel) g g' hg hg').2.1 (by decide) 1 (by decide) (Or.inr (by decide))
  norm_num at hsub
  exact ⟨g, g', hg, hg', hsub⟩

-- Case (iii): odd `n = 5`, `s + 1 = 1 = 1^2` gives `4(g' - g) = (5 - 6 + 9) * 42 = 336`,
-- and `s + 1 = 2 = 1 * 2` gives `4(g' - g) = (5 - 6 + 3) * 42 = 84`.
example : ∃ g₀ g₁ g₂ : ℤ,
    IsGenFrobeniusNumber (triangularTriple 5) 0 g₀ ∧
      IsGenFrobeniusNumber (triangularTriple 5) 1 g₁ ∧
      IsGenFrobeniusNumber (triangularTriple 5) 2 g₂ ∧
      4 * (g₁ - g₀) = 336 ∧ 4 * (g₂ - g₁) = 84 := by
  obtain ⟨g₀, hg₀, _⟩ := isGenFrobeniusNumber_triangularTriple 5 0 (by decide +kernel)
  obtain ⟨g₁, hg₁, _⟩ := isGenFrobeniusNumber_triangularTriple 5 1 (by decide +kernel)
  obtain ⟨g₂, hg₂, _⟩ := isGenFrobeniusNumber_triangularTriple 5 2 (by decide +kernel)
  have h1 := ((isGenFrobeniusNumber_triangularTriple_succ_sub 5 0
    (by decide +kernel) g₀ g₁ hg₀ hg₁).2.2 (by decide) 1 (by decide)).1 (by decide)
  have h2 := ((isGenFrobeniusNumber_triangularTriple_succ_sub 5 1
    (by decide +kernel) g₁ g₂ hg₁ hg₂).2.2 (by decide) 1 (by decide)).2 (by decide)
  norm_num at h1 h2
  exact ⟨g₀, g₁, g₂, hg₀, hg₁, hg₂, h1, h2⟩

-- Negative / boundary-necessity tests:

-- At `n = 0`, the bound fails for every `s`, and at `s = 3` the true Frobenius number `-1`
-- violates the closed-form formula (which would require `4(-1 + 1) = 12`).
example (s : ℕ) : ¬ triangularFrobeniusBound 0 s < 0 := by
  have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
  have hsq : 1 ≤ Nat.sqrt (s + 1) := Nat.le_sqrt.mpr (by omega)
  simp only [triangularFrobeniusBound, ite_eq_left h0, Nat.cast_zero]
  omega

-- Below the bound at `n = 1, s = 1`, `triangularTriple 1 = ![1, 3, 6]` has Frobenius number `2`,
-- whereas the formula from Theorem 1 would predict `5`.
private theorem triangularTriple_one_level_one :
    IsGenFrobeniusNumber (triangularTriple 1) 1 2 := by
  rw [triangularTriple_one]
  constructor
  · rw [frobeniusRepCount_triple_eq_card 1 3 6 2 (by decide) (by decide) (by decide),
      ENat.natCast_le_natCast]
    decide +kernel
  · intro m hm
    have hm3 : 3 ≤ m := by omega
    let x0 : Fin 3 → ℕ := ![m.toNat, 0, 0]
    let x1 : Fin 3 → ℕ := ![(m - 3).toNat, 1, 0]
    let S : Set (Fin 3 → ℕ) := {x | ∑ i, (x i : ℤ) * (![1, 3, 6] : Fin 3 → ℕ) i = m}
    have hx0 : x0 ∈ S := by
      change ∑ i, (x0 i : ℤ) * (![1, 3, 6] : Fin 3 → ℕ) i = m
      simp only [Fin.sum_univ_three, x0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      omega
    have hx1 : x1 ∈ S := by
      change ∑ i, (x1 i : ℤ) * (![1, 3, 6] : Fin 3 → ℕ) i = m
      simp only [Fin.sum_univ_three, x1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      omega
    have hne : x0 ≠ x1 := by
      intro h
      have h1 : x0 1 = x1 1 := congrFun h 1
      simp [x0, x1] at h1
    have hsub : (↑({x0, x1} : Finset (Fin 3 → ℕ)) : Set (Fin 3 → ℕ)) ⊆ S := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard : ((2 : ℕ) : ℕ∞) ≤ S.encard := by
      calc
        ((2 : ℕ) : ℕ∞) = (({x0, x1} : Finset (Fin 3 → ℕ)).card : ℕ∞) := by
          rw [Finset.card_pair hne]
        _ = (↑({x0, x1} : Finset (Fin 3 → ℕ)) : Set (Fin 3 → ℕ)).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard]
        _ ≤ S.encard := Set.encard_le_encard hsub
    exact (ENat.natCast_lt_natCast.mpr (by decide : 1 < 2)).trans_le hcard

example : ¬ triangularFrobeniusBound 1 1 < 1 ∧
    IsGenFrobeniusNumber (triangularTriple 1) 1 2 ∧
    ¬ IsGenFrobeniusNumber (triangularTriple 1) 1 5 := by
  refine ⟨by decide +kernel, triangularTriple_one_level_one, fun h5 => ?_⟩
  have h := triangularTriple_one_level_one.unique h5
  omega

-- At `n = 5, s = 0`, `s + 1 = 1 = 1^2` does not satisfy the generic difference `6 * 42 = 252`.
example : ∃ g₀ g₁ : ℤ,
    IsGenFrobeniusNumber (triangularTriple 5) 0 g₀ ∧
      IsGenFrobeniusNumber (triangularTriple 5) 1 g₁ ∧
      4 * (g₁ - g₀) ≠ 6 * ((5 + 1) * (5 + 2)) := by
  obtain ⟨g₀, hg₀, _⟩ := isGenFrobeniusNumber_triangularTriple 5 0 (by decide +kernel)
  obtain ⟨g₁, hg₁, _⟩ := isGenFrobeniusNumber_triangularTriple 5 1 (by decide +kernel)
  have h1 := ((isGenFrobeniusNumber_triangularTriple_succ_sub 5 0
    (by decide +kernel) g₀ g₁ hg₀ hg₁).2.2 (by decide) 1 (by decide)).1 (by decide)
  refine ⟨g₀, g₁, hg₀, hg₁, ?_⟩
  omega

end MathlibExtTest.NumberTheory.GeneralizedFrobeniusTriangularValues
