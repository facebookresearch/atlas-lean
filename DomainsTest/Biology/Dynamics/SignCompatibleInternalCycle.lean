/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.SignCompatibleInternalCycle

/-!
# Tests for loops scaling and sign-vector invariance

The non-degenerate instance `A = !![1, -1, 0]`, `v = ![1, 1, 1]`: the kernel of `A` is the
plane `x 0 = x 1`, and `x = ![1, 1, 0]` is a loop of `v` whose sign pattern uses both
disjuncts (matching signs at `0` and `1`, a zero sign at `2`). Both cases of
`containsLoop_smul_and_sign_invariance` are exercised: positive scaling by `c = 2` keeps
`x` a loop, and sign-vector invariance transfers `ContainsLoop` between `v` and
`w = ![3, 5, 7]` in both directions.

`IsSignCompatibleInternalCycle` and `IsLoopless` are tested on a network with two metabolites
`A`, `B` and four reactions: the internal conversions `A → B` and `B → A`, an intake of `A` and
an outtake of `B`. Running both conversions once, `k = ![1, 1, 0, 0]`, is a sign-compatible
internal cycle of a flux whose two internal coordinates are positive; when they have opposite
signs neither `k` nor `-k` is one; and a flux with `B → A` inactive is loopless. With every
reaction internal, a flux fails to be loopless exactly when it satisfies `ContainsLoop`, for any
matrix and flux.
-/

namespace DomainsTest.Biology.Dynamics.SignCompatibleInternalCycle

open Matrix
open WantedExt.Biology.LooplessFluxWanted (ContainsLoop)
open WantedExt.Biology.SignCompatibleInternalCycleWanted (containsLoop_smul_and_sign_invariance
  IsSignCompatibleInternalCycle IsLoopless)

/-- The instance stoichiometric matrix: its kernel is the plane `x 0 = x 1`. -/
private def A : Matrix (Fin 1) (Fin 3) ℝ := !![1, -1, 0]

/-- The instance internal flux. -/
private def v : Fin 3 → ℝ := ![1, 1, 1]

/-- The instance loop of `v`: matches signs at `0` and `1`, vanishes at `2`. -/
private def x : Fin 3 → ℝ := ![1, 1, 0]

/-- A flux with the same sign vector as `v` but different values. -/
private def w : Fin 3 → ℝ := ![3, 5, 7]

/-- The instance loop is nonzero. -/
private theorem hx0 : x ≠ 0 := by
  simp only [x]
  exact Function.ne_iff.mpr ⟨0, by simp⟩

/-- The instance loop lies in the kernel of `A`. -/
private theorem hAx : A *ᵥ x = 0 := by
  simp only [A, x]
  ext i
  fin_cases i
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Matrix.cons_val_two]

/-- The instance loop is sign-compatible with `v`. -/
private theorem hsign :
    ∀ i, Real.sign (x i) = Real.sign (v i) ∨ Real.sign (x i) = 0 := by
  simp only [x, v]
  intro i
  fin_cases i
  · left
    simp
  · left
    simp
  · right
    simp [Matrix.cons_val_two]

/-- The instance loop is also sign-compatible with `w`. -/
private theorem hsign_w :
    ∀ i, Real.sign (x i) = Real.sign (w i) ∨ Real.sign (x i) = 0 := by
  simp only [x, w]
  intro i
  fin_cases i
  · left
    simp
    rw [Real.sign_of_pos (show (0 : ℝ) < 3 by norm_num)]
  · left
    simp
    rw [Real.sign_of_pos (show (0 : ℝ) < 5 by norm_num)]
  · right
    simp [Matrix.cons_val_two]

/-- `v` and `w` share the same sign vector. -/
private theorem hsigns : ∀ i, Real.sign (v i) = Real.sign (w i) := by
  simp only [v, w]
  intro i
  fin_cases i
  · simp
    rw [Real.sign_of_pos (show (0 : ℝ) < 3 by norm_num)]
  · simp
    rw [Real.sign_of_pos (show (0 : ℝ) < 5 by norm_num)]
  · simp [Matrix.cons_val_two]
    rw [Real.sign_of_pos (show (0 : ℝ) < 7 by norm_num)]

/-- Positive scaling by `2` keeps the instance loop a loop of `v`. -/
example : (2 : ℝ) • x ≠ 0 ∧ A *ᵥ ((2 : ℝ) • x) = 0 ∧
    ∀ i, Real.sign (((2 : ℝ) • x) i) = Real.sign (v i) ∨
      Real.sign (((2 : ℝ) • x) i) = 0 :=
  (containsLoop_smul_and_sign_invariance A v).1 2 x (by norm_num) hx0 hAx hsign

/-- The instance flux contains a loop. -/
example : ContainsLoop A v := ⟨x, hx0, hAx, hsign⟩

/-- `ContainsLoop` transfers from `v` to `w` along equal sign vectors. -/
example : ContainsLoop A w :=
  ((containsLoop_smul_and_sign_invariance A v).2 w hsigns).mp ⟨x, hx0, hAx, hsign⟩

/-- `ContainsLoop` transfers back from `w` to `v`. -/
example : ContainsLoop A v :=
  ((containsLoop_smul_and_sign_invariance A v).2 w hsigns).mpr ⟨x, hx0, hAx, hsign_w⟩

/-- Two metabolites `A`, `B` (rows) and four reactions (columns): `A → B`, `B → A`, an intake of
`A` and an outtake of `B`. -/
private def S2 : Matrix (Fin 2) (Fin 4) ℝ := !![-1, 1, 1, 0; 1, -1, 0, -1]

/-- The internal reactions: the two conversions. -/
private def I2 : Set (Fin 4) := {0, 1}

/-- Both conversions run once, the exchange reactions not at all. -/
private def k2 : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- With both internal fluxes positive, `k2` is a sign-compatible internal cycle. -/
example : IsSignCompatibleInternalCycle S2 I2 ![1, 1, 1, 1] k2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [k2] at this
  · intro r hr
    fin_cases r <;> simp_all [I2, k2]
  · ext i
    fin_cases i <;> simp [S2, k2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · intro r hr _
    fin_cases r <;> simp_all [I2, k2]

/-- Hence that flux is not loopless. -/
example : ¬ IsLoopless S2 I2 ![1, 1, 1, 1] := by
  intro h
  apply h
  refine ⟨k2, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [k2] at this
  · intro r hr
    fin_cases r <;> simp_all [I2, k2]
  · ext i
    fin_cases i <;> simp [S2, k2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · intro r hr _
    fin_cases r <;> simp_all [I2, k2]

/-- With internal fluxes of opposite signs, `k2` is not a sign-compatible internal cycle. -/
example : ¬ IsSignCompatibleInternalCycle S2 I2 ![1, -1, 1, 1] k2 := by
  rintro ⟨-, -, -, h⟩
  have := h 1 (by simp [I2]) (by simp [k2])
  norm_num [k2] at this

/-- Nor is `-k2`. -/
example : ¬ IsSignCompatibleInternalCycle S2 I2 ![1, -1, 1, 1] (-k2) := by
  rintro ⟨-, -, -, h⟩
  have := h 0 (by simp [I2]) (by simp [k2])
  norm_num [k2] at this

/-- With `B → A` inactive, the flux is loopless: a cycle would vanish at `B → A` and on the
exchange reactions, and the balance of `A` then forces it to vanish at `A → B` too. -/
example : IsLoopless S2 I2 ![1, 0, 1, 1] := by
  rintro ⟨k, hk0, hkE, hSk, hsign⟩
  have h2 : k 2 = 0 := hkE 2 (by simp [I2])
  have h3 : k 3 = 0 := hkE 3 (by simp [I2])
  have h1 : k 1 = 0 := by
    by_contra hne
    have := (hsign 1 (by simp [I2]) hne).1
    simp at this
  have hrow : (S2 *ᵥ k) 0 = 0 := by rw [hSk]; rfl
  have h0 : k 0 = 0 := by
    simpa [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h1, h2, h3] using hrow
  apply hk0
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The clause on an active internal reaction is the sign condition of `ContainsLoop`. -/
private theorem active_iff_sign (a b : ℝ) :
    (a ≠ 0 → b ≠ 0 ∧ 0 < a * b) ↔ (Real.sign a = Real.sign b ∨ Real.sign a = 0) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · norm_num [Real.sign_of_neg ha, Real.sign_of_neg hb, ha.ne, hb.ne, mul_pos_of_neg_of_neg ha hb]
  · norm_num [Real.sign_of_neg ha, ha.ne]
  · norm_num [Real.sign_of_neg ha, Real.sign_of_pos hb, ha.ne,
      not_lt.mpr (mul_neg_of_neg_of_pos ha hb).le]
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Real.sign_of_pos ha, Real.sign_of_neg hb, ha.ne',
      not_lt.mpr (mul_neg_of_pos_of_neg ha hb).le]
  · norm_num [Real.sign_of_pos ha, ha.ne']
  · norm_num [Real.sign_of_pos ha, Real.sign_of_pos hb, ha.ne', hb.ne', mul_pos ha hb]

/-- With every reaction internal, a flux fails to be loopless exactly when it contains a loop in
the sense of `ContainsLoop`. -/
example {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ¬ IsLoopless S Set.univ v ↔ ContainsLoop S v := by
  unfold IsLoopless IsSignCompatibleInternalCycle ContainsLoop
  rw [not_not]
  constructor
  · rintro ⟨k, hk0, -, hSk, hk⟩
    exact ⟨k, hk0, hSk, fun i => (active_iff_sign (k i) (v i)).mp (hk i (Set.mem_univ i))⟩
  · rintro ⟨x, hx0, hAx, hx⟩
    exact ⟨x, hx0, fun r hr => absurd (Set.mem_univ r) hr, hAx,
      fun r _ => (active_iff_sign (x r) (v r)).mpr (hx r)⟩

end DomainsTest.Biology.Dynamics.SignCompatibleInternalCycle
