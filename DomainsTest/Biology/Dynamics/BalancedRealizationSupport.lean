/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.BalancedRealizationSupport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Feasibility, input size and finite-precision input -/

namespace DomainsTest.Biology.Dynamics.BalancedRealizationSupport

open Domains.Biology.Dynamics.BalancedRealizationLP Matrix

-- The numbers of real variables and rows are polynomial in the counts of species and
-- complexes. This statement counts coefficients, not the bits in an arbitrary real.
example (n m : ℕ) : Fintype.card (Fin m × Fin m) = m * m ∧
    Fintype.card (Option (Fin n) × Fin m) = (n + 1) * m ∧
    Fintype.card {p : Fin m × Fin m // p.2 < p.1} ≤ m * m := by
  refine ⟨by simp, by simp, ?_⟩
  simpa using Fintype.card_subtype_le (fun p : Fin m × Fin m => p.2 < p.1)

-- With no complexes there is still one feasible zero vector, with empty support.
example : ∃ y ∈ balancedFeasible (0 : Matrix (Fin 1) (Fin 0) ℕ) 0
      (complexMatrix (fun _ : Fin 0 => (1 : ℝ))), ∀ p, y p = 0 := by
  refine ⟨0, ⟨le_rfl, ?_, by simp⟩, fun _ => rfl⟩
  funext p
  exact p.2.elim0

/-- At concentration one, test realizability of `-t x + t x²` on the two complexes `X, 2X`.

Sources: Test family derived here from Szederkényi–Hangos, §§3.1–3.2. -/
private def pairFeasible (t : ℝ) : Prop :=
  ∃ K : Matrix (Fin 2) (Fin 2) ℝ,
    Realizes (!![1, 2] : Matrix (Fin 1) (Fin 2) ℕ) !![-t, t] K ∧ K *ᵥ 1 = 0

private theorem pairFeasible_iff {t : ℝ} (ht : 0 ≤ t) : pairFeasible t ↔ t = 0 := by
  constructor
  · rintro ⟨K, ⟨hm, hc, hn⟩, _⟩
    have h := congrFun (congrFun hm 0) 0
    have h0 := hc 0
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h h0
    linarith [hn 1 0 (by decide)]
  · rintro rfl
    refine ⟨0, ⟨?_, by simp, by simp⟩, by simp⟩
    ext i j
    fin_cases i
    fin_cases j <;> norm_num

-- The counterexample family is kinetic: X → 0 and 2X → 3X, both at rate t,
-- give -t x + t x². The state x = 1 is a positive steady state for every t ≥ 0.
example (t : ℝ) (ht : 0 ≤ t) :
    let Y : Matrix (Fin 1) (Fin 4) ℕ := !![0, 1, 2, 3]
    let M : Matrix (Fin 1) (Fin 4) ℝ := !![0, -t, t, 0]
    (∃ K, Realizes Y M K) ∧ M *ᵥ activity Y (fun _ => 1) = 0 := by
  dsimp only
  let K : Matrix (Fin 4) (Fin 4) ℝ := !![0, t, 0, 0; 0, -t, 0, 0; 0, 0, -t, 0; 0, 0, t, 0]
  refine ⟨⟨K, ?_, ?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ, K]
    linarith
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_succ, K]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [K] at * <;> linarith
  · funext i
    fin_cases i
    simp [Matrix.mulVec_apply_eq_sum, activity,
      Domains.Biology.Dynamics.ComplexDetailedBalance.monomial_eq_prod, Fin.sum_univ_succ]

-- No solver inspecting a finite prefix at the zero name can decide even this family
-- for arbitrary real coefficients presented by rational approximations of error 2⁻ⁿ.
-- This obstruction is absent for the usual finite binary encoding of rational LP data.
example : ¬ ∃ D : (ℕ → ℚ) → Bool,
    (∃ N, ∀ q : ℕ → ℚ, (∀ n < N, q n = 0) → D q = D (fun _ => 0)) ∧
    ∀ (t : ℝ) (q : ℕ → ℚ), 0 ≤ t → (∀ n, |(q n : ℝ) - t| ≤ (1 / 2 : ℝ) ^ n) →
      (D q = true ↔ pairFeasible t) := by
  rintro ⟨D, ⟨N, hN⟩, correct⟩
  have h0 : D (fun _ => 0) = true := (correct 0 _ le_rfl (by
    intro n
    simp)).mpr ((pairFeasible_iff le_rfl).mpr rfl)
  let t := (1 / 2 : ℚ) ^ N
  let q (n : ℕ) : ℚ := if n < N then 0 else t
  have ht : (0 : ℝ) < (t : ℝ) := by dsimp [t]; positivity
  have hq : ∀ n, |(q n : ℝ) - (t : ℝ)| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    by_cases h : n < N
    · simp only [q, ite_eq_left h, Rat.cast_zero, zero_sub, abs_neg, abs_of_pos ht]
      have hcast : (t : ℝ) = (1 / 2 : ℝ) ^ N := by
        simp only [t, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      rw [hcast]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le
    · simp [q, h]
  have hD := (hN q (by intro n hn; simp [q, hn])).trans h0
  exact ht.ne' ((pairFeasible_iff ht.le).mp ((correct _ _ ht.le hq).mp hD))

end DomainsTest.Biology.Dynamics.BalancedRealizationSupport
