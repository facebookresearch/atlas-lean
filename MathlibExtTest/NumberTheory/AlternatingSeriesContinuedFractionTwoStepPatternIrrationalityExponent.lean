/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlternatingSeriesContinuedFractionTwoStepPatternIrrationalityExponent

open Filter MetaMathlibExt

namespace MathlibExtTest.NumberTheory.AlternatingSeriesContinuedFractionTwoStepPatternIrrationalityExponent

private noncomputable def ξ : ℝ :=
  let q := twoStepPatternDen 2 (fun _ => 1)
  ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))

-- With ω identically one, all log ratios are zero, including at the initial index.
private theorem constant_log_limsup :
    Filter.limsup (fun n : ℕ => ((Real.log (1 : ℝ) /
      Real.log (twoStepPatternDen 2 (fun _ => 1) (2 * n)) : ℝ) : EReal)) atTop = 0 := by
  simp

-- At β = 2 and ω = 1, the exponent bound is 4; use it at the exponent 3.
example : LiouvilleWith 3 ξ := by
  refine (twoStepPattern_irrationalityExponent 2 (by decide) (fun _ => 1)
    (fun _ => by decide)).1 3 ?_
  simp only [Nat.cast_one, constant_log_limsup, add_zero]
  change ((3 : ℝ) : EReal) < ((2 + 2 : ℝ) : EReal)
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

-- The base of the exponent bound holds at β = 2 and ω = 1.
example : (2 + (2 : ℕ) : EReal) ≤ 2 + (2 : ℕ) +
    Filter.limsup (fun n : ℕ => ((Real.log (((fun _ => 1) n : ℕ) : ℝ) /
      Real.log (twoStepPatternDen 2 (fun _ => 1) (2 * n)) : ℝ) : EReal)) Filter.atTop :=
  (twoStepPattern_irrationalityExponent 2 (by decide) (fun _ => 1)
    (fun _ => by decide)).2.1

-- At β = 2 and ω = 1, the two-step sum is transcendental.
example : Transcendental ℤ ξ :=
  (twoStepPattern_irrationalityExponent 2 (by decide) (fun _ => 1)
    (fun _ => by decide)).2.2

private noncomputable def ξ' : ℝ :=
  let q := twoStepPatternDen 2 (fun n => n + 2)
  ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))

-- At β = 2 with varying coefficients, exponents below 4 work via the base bound.
example : LiouvilleWith (7 / 2) ξ' := by
  have hbase := (twoStepPattern_irrationalityExponent 2 (by decide) (fun n => n + 2)
    (fun n => by omega)).2.1
  refine (twoStepPattern_irrationalityExponent 2 (by decide) (fun n => n + 2)
    (fun n => by omega)).1 (7 / 2) (lt_of_lt_of_le ?_ hbase)
  change ((7 / 2 : ℝ) : EReal) < ((2 + 2 : ℝ) : EReal)
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

-- At β = 2 with varying coefficients, the two-step sum is transcendental.
example : Transcendental ℤ ξ' :=
  (twoStepPattern_irrationalityExponent 2 (by decide) (fun n => n + 2)
    (fun n => by omega)).2.2

-- Successive approximations to weights with `ω n = q (2 * n)`: the `n`th one is
-- correct below `n`, since `q (2 * n)` depends only on earlier weights.
private def wtAux : ℕ → (ℕ → ℕ)
  | 0 => fun _ => 1
  | n + 1 => Function.update (wtAux n) n (twoStepPatternDen 1 (wtAux n) (2 * n))

-- Weights with `ω n` equal to the two-step denominator `q (2 * n)` at `β = 1`.
private def ωSelf : ℕ → ℕ := fun n => wtAux (n + 1) n

-- Each approximation agrees with the weights below its index.
private theorem wtAux_prefix (n : ℕ) : ∀ k, k < n → wtAux n k = ωSelf k := by
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro k hk
    by_cases hkn : k = n
    · subst hkn; rfl
    · have hk' : k < n := by omega
      have e : wtAux (n + 1) =
          Function.update (wtAux n) n (twoStepPatternDen 1 (wtAux n) (2 * n)) := by
        rw [wtAux]
      rw [e, Function.update_of_ne hkn]
      exact ih k hk'

-- The denominator at `2 * n` depends only on weights below `n`.
private theorem den_congr (ω₁ ω₂ : ℕ → ℕ) (n : ℕ)
    (hagree : ∀ k, k < n → ω₁ k = ω₂ k) :
    ∀ m, m ≤ 2 * n → twoStepPatternDen 1 ω₁ m = twoStepPatternDen 1 ω₂ m := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero => intro; simp [twoStepPatternDen]
  | one =>
    intro hm
    simp only [twoStepPatternDen]
    exact hagree 0 (by omega)
  | more j ih₀ ih₁ =>
    intro hm
    simp only [twoStepPatternDen]
    split_ifs with h
    · rw [ih₀ (by omega), ih₁ (by omega)]
    · rw [hagree (j / 2 + 1) (by omega), ih₀ (by omega), ih₁ (by omega)]

-- The weights satisfy `ω n = q (2 * n)`.
private theorem ωSelf_eq (n : ℕ) : ωSelf n = twoStepPatternDen 1 ωSelf (2 * n) := by
  have e : wtAux (n + 1) =
      Function.update (wtAux n) n (twoStepPatternDen 1 (wtAux n) (2 * n)) := by
    rw [wtAux]
  have hsame : wtAux (n + 1) n = twoStepPatternDen 1 (wtAux n) (2 * n) := by
    rw [e]
    exact Function.update_self _ _ _
  calc ωSelf n = wtAux (n + 1) n := rfl
    _ = twoStepPatternDen 1 (wtAux n) (2 * n) := hsame
    _ = twoStepPatternDen 1 ωSelf (2 * n) :=
        den_congr (wtAux n) ωSelf n (fun k hk => wtAux_prefix n k hk) _ le_rfl

-- The first denominator for the self-referential weights equals one.
private theorem den_one : twoStepPatternDen 1 ωSelf 1 = 1 := by
  simp only [twoStepPatternDen]
  rw [ωSelf_eq]
  simp [twoStepPatternDen]

-- The denominators for the self-referential weights are positive.
private theorem den_pos (m : ℕ) : 0 < twoStepPatternDen 1 ωSelf m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [twoStepPatternDen]
  | one =>
    have h1 := den_one
    omega
  | more j ih₀ ih₁ =>
    simp only [twoStepPatternDen]
    split_ifs with h
    · omega
    · omega

-- The weights are positive.
private theorem ωSelf_pos (n : ℕ) : 0 < ωSelf n := by
  rw [ωSelf_eq]
  exact den_pos _

-- The denominators dominate their index.
private theorem den_ge (j : ℕ) : j ≤ twoStepPatternDen 1 ωSelf j := by
  induction j using Nat.twoStepInduction with
  | zero => exact Nat.zero_le _
  | one =>
    have h1 := den_one
    omega
  | more j ih₀ ih₁ =>
    simp only [twoStepPatternDen]
    split_ifs with h
    · have hp₀ := den_pos j
      have hp₁ := den_pos (j + 1)
      omega
    · have hpos : 0 < ωSelf (j / 2 + 1) * twoStepPatternDen 1 ωSelf j ^ 1 :=
        Nat.mul_pos (ωSelf_pos _) (pow_pos (den_pos _) _)
      have hle := Nat.le_mul_of_pos_left (twoStepPatternDen 1 ωSelf (j + 1)) hpos
      omega

-- For the self-referential weights, the log ratio is eventually one.
private theorem ωSelf_ratio_eventually :
    (fun n : ℕ => ((Real.log (ωSelf n) /
      Real.log (twoStepPatternDen 1 ωSelf (2 * n)) : ℝ) : EReal))
      =ᶠ[Filter.atTop] fun _ => ((1 : ℝ) : EReal) := by
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h2 : 1 < twoStepPatternDen 1 ωSelf (2 * n) := by
    have hge := den_ge (2 * n)
    omega
  have hlog : Real.log (twoStepPatternDen 1 ωSelf (2 * n)) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast h2))
  rw [ωSelf_eq, div_self hlog]

-- For the self-referential weights, `L = 1`.
private theorem ωSelf_limsup :
    Filter.limsup (fun n : ℕ => ((Real.log (ωSelf n) /
      Real.log (twoStepPatternDen 1 ωSelf (2 * n)) : ℝ) : EReal)) Filter.atTop
      = ((1 : ℝ) : EReal) := by
  rw [Filter.limsup_congr ωSelf_ratio_eventually, Filter.limsup_const]

private noncomputable def ξ'' : ℝ :=
  let q := twoStepPatternDen 1 ωSelf
  ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))

-- At β = 1 with self-referential weights, `L = 1`, so exponents below 4 work; use
-- `7 / 2`, above the base bound `3`.
example : LiouvilleWith (7 / 2) ξ'' := by
  refine (twoStepPattern_irrationalityExponent 1 (by decide) ωSelf ωSelf_pos).1
    (7 / 2) ?_
  simp only [ωSelf_limsup, Nat.cast_one]
  change ((7 / 2 : ℝ) : EReal) < ((2 + 1 + 1 : ℝ) : EReal)
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

-- At β = 1 with self-referential weights, the two-step sum is transcendental.
example : Transcendental ℤ ξ'' :=
  (twoStepPattern_irrationalityExponent 1 (by decide) ωSelf ωSelf_pos).2.2

end MathlibExtTest.NumberTheory.AlternatingSeriesContinuedFractionTwoStepPatternIrrationalityExponent
