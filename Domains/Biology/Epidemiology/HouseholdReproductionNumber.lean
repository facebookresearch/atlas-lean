/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

/-!
# Expected case counts with no global transmission

With zero mean global transmission, the household matrix shifts the vector of past household
counts without creating new households. For household-model weights, the expected global count
in generation `n` equals the initial household's expected count in generation `n` for `n < n_H`
and is zero thereafter. In particular, if `n_H ≥ 1`, `μ_0 = 1`, and `μ_i ≥ 0` for every `i`, the
`n`th roots of the expected case counts tend to 0.

## References

* Lorenzo Pellis, Frank Ball and Pieter Trapman, *Reproduction numbers for epidemic models with
  households and other social structures. I. Definition and calculation of R₀*, Mathematical
  Biosciences 235 (2012), no. 1, pp. 85–97. The zero-transmission result follows from Eq. (3.2)
  and the recurrences in Section 3.2.3 (Lemmas 1–2, in particular Eqs. (3.13)–(3.14)), without
  the positive regularity used in the proof of Theorem 1.
-/

open Filter Topology

namespace WantedExt.Biology.Epidemiology.HouseholdReproductionNumberWanted

variable {nH : ℕ}

@[expose] public section

/-- The matrix `A_{n_H}` of Pellis, Ball and Trapman (2012, Eq. (3.2)): its first column is
`(μ_G μ_0, …, μ_G μ_{n_H-1})`, it has ones on the superdiagonal, and zeros elsewhere. -/
def householdMatrix (μG : ℝ) (μ : Fin nH → ℝ) : Matrix (Fin nH) (Fin nH) ℝ :=
  fun i j => (if (j : ℕ) = 0 then μG * μ i else 0) + (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)

/-- The expected number `x_n = ∑_i μ_i u_{n-i}` of cases in global generation `n`, where
`(u_n, …, u_{n-n_H+1}) = e₀ A^n` are the expected numbers of households infected in the last
`n_H` global generations (Lemmas 1–2). -/
noncomputable def expectedCases (μG : ℝ) (μ : Fin nH → ℝ) (n : ℕ) : ℝ :=
  ∑ i, μ i * (Matrix.vecMul (Pi.single ⟨0, Fin.pos i⟩ 1) (householdMatrix μG μ ^ n) i)

end

private lemma householdMatrix_zero_pow_apply (μ : Fin nH → ℝ) (n : ℕ) (i j : Fin nH) :
    (householdMatrix 0 μ ^ n) i j = if j.val = i.val + n then 1 else 0 := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : j.val = i.val + (n + 1)
    · have hk : i.val + n < nH := by omega
      let k : Fin nH := ⟨i.val + n, hk⟩
      rw [ite_eq_left h, Finset.sum_eq_single k]
      · simp [ih, k, householdMatrix, h, Nat.add_assoc]
      · intro l _ hl
        have hl' : l.val ≠ i.val + n := fun he => hl (Fin.ext he)
        simp [ih, hl']
      · simp
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k.val = i.val + n
      · have hkj : j.val ≠ k.val + 1 := by omega
        simp [householdMatrix, hkj]
      · simp [ih, hk]

/-- **Case counts without global transmission.** For any real weights `μ`, `expectedCases 0 μ n`
equals `μ ⟨n, h⟩` when `h : n < nH`, and is zero when `nH ≤ n`. -/
public theorem expectedCases_zero (μ : Fin nH → ℝ) (n : ℕ) :
    expectedCases 0 μ n = if h : n < nH then μ ⟨n, h⟩ else 0 := by
  simp only [expectedCases, Matrix.single_one_vecMul, Matrix.row_apply,
    householdMatrix_zero_pow_apply, zero_add, mul_ite, mul_one, mul_zero]
  by_cases h : n < nH
  · rw [dite_eq_left h]
    let i : Fin nH := ⟨n, h⟩
    have hi (j : Fin nH) : j.val = n ↔ j = i := by
      change j.val = i.val ↔ j = i
      exact Fin.ext_iff.symm
    simp only [hi, Fintype.sum_ite_eq', i]
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hi : i.val = n => h (hi ▸ i.isLt))

/-- **No global transmission** (Pellis, Ball and Trapman 2012, Section 3, the case `μ_G = 0`
of Theorem 1). Let `n_H ≥ 1`, `μ_0 = 1` and `μ_i ≥ 0` for all `i`. If `μ_G = 0`, then
`x_n^(1/n) → 0`, so the household `R₀` is `0`.

Source: Pellis, Ball and Trapman (2012), Theorem 1. -/
public theorem tendsto_expectedCases_rpow_of_zero (hnH : 0 < nH) (μ : Fin nH → ℝ)
    (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i) :
    Tendsto (fun n : ℕ => expectedCases 0 μ n ^ ((1 : ℝ) / n)) atTop (𝓝 0) := by
  -- These assumptions describe the model; the finite support does not need them.
  have _ := hμ0
  have _ := hμ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop nH] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hnH.trans_le hn))
  rw [expectedCases_zero, dite_eq_right (not_lt_of_ge hn), Real.zero_rpow (one_div_ne_zero hn0)]

end WantedExt.Biology.Epidemiology.HouseholdReproductionNumberWanted
