/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.EntropyReduction
public import MathlibExt.Probability.ProbabilityMassFunction.MapBind
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Tests for entropy reduction of features and bit queries

The law `law4` on `Fin 4` has the probabilities `(1/2, 1/4, 1/8, 1/8)` and the Shannon entropy
`7/4` bits. Its bit queries:

* `X a = [a = 0]` answers `1` with probability `1/2`. Its blocks `{1, 2, 3}` and `{0}` carry the
  renormalized laws `(1/2, 1/4, 1/4)` and `(1)`, of entropies `3/2` and `0`, so
  `H(Ω | X) = (1/2)(3/2) + (1/2) 0 = 3/4` and `R(Ω, X) = 7/4 - 3/4 = 1`, the binary entropy of
  `1/2`, computed here from the definitions.
* `Y a = [a = 3]` answers `1` with probability `1/8`; `X` has the maximum entropy among `X` and
  `Y`, the split of `X` is balanced (`|1/2 - 1/2| = 0`) while that of `Y` is not
  (`|7/8 - 1/8| = 3/4`), and `R(Ω, Y) < R(Ω, X) = 1`.
* `Z a = false` answers `1` with probability `0`: its block `{Z = 1}` is empty, of probability
  and entropy `0`, `H(Ω | Z) = H(Ω)` and `R(Ω, Z) = 0`; likewise `T a = true` answers `1` with
  probability `1`, its block `{T = 0}` is empty and `R(Ω, T) = 0`.
* `R(Ω, X) = 1` is also the mutual information of the joint law of `(X, ω)`.

The fair law on `Bool` has entropy `1`, the boundary case `E = 1`, where the bound `f(1) = 1/2` is
attained; the law `(3/4, 1/4)` on `Bool` has entropy `h₂(3/4) < 1` and its largest probability
`3/4` is exactly `f(h₂(3/4))`.
-/

set_option autoImplicit false

open Real InformationTheory
open scoped ENNReal

namespace MathlibExtTest.InformationTheory.EntropyReduction

/-- The law on a finite type with the nonnegative real probabilities `q`, which sum to `1`. -/
noncomputable def lawOf {γ : Type*} [Fintype γ] (q : γ → ℝ) (hq : ∀ c, 0 ≤ q c)
    (hs : ∑ c, q c = 1) : PMF γ :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (q c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ hq c, hs, ENNReal.ofReal_one])

theorem lawOf_apply {γ : Type*} [Fintype γ] (q : γ → ℝ) (hq : ∀ c, 0 ≤ q c)
    (hs : ∑ c, q c = 1) (c : γ) : (lawOf q hq hs c).toReal = q c := by
  rw [lawOf, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq c)]

/-! ### A law on four outcomes -/

/-- The probabilities `(1/2, 1/4, 1/8, 1/8)`. -/
noncomputable def q4 : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 8, 1 / 8]

@[simp] theorem q4_zero : q4 0 = 1 / 2 := rfl

@[simp] theorem q4_one : q4 1 = 1 / 4 := rfl

@[simp] theorem q4_two : q4 2 = 1 / 8 := rfl

@[simp] theorem q4_three : q4 3 = 1 / 8 := rfl

theorem q4_nonneg (c : Fin 4) : 0 ≤ q4 c := by
  fin_cases c <;> norm_num

theorem q4_sum : ∑ c, q4 c = 1 := by
  rw [Fin.sum_univ_four]
  norm_num

/-- The law `(1/2, 1/4, 1/8, 1/8)` on `Fin 4`. -/
noncomputable def law4 : PMF (Fin 4) := lawOf q4 q4_nonneg q4_sum

theorem law4_apply (c : Fin 4) : (law4 c).toReal = q4 c := lawOf_apply _ _ _ c

theorem log_quarter : log (1 / 4 : ℝ) = -2 * log 2 := by
  rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, log_inv, log_pow]
  push_cast
  ring

theorem log_eighth : log (1 / 8 : ℝ) = -3 * log 2 := by
  rw [show (1 / 8 : ℝ) = (2 ^ 3)⁻¹ by norm_num, log_inv, log_pow]
  push_cast
  ring

theorem log_half : log (1 / 2 : ℝ) = -log 2 := by
  rw [one_div, log_inv]

/-- `H(law4) = 7/4` bits. -/
theorem shannonEntropy_law4 : shannonEntropy law4 = 7 / 4 := by
  rw [shannonEntropy, Fin.sum_univ_four]
  simp only [law4_apply, q4_zero, q4_one, q4_two, q4_three, negMulLog, log_half, log_quarter,
    log_eighth]
  field_simp
  ring

/-- The query `X a = [a = 0]`. -/
def X (a : Fin 4) : Bool := decide (a = 0)

/-- The query `Y a = [a = 3]`. -/
def Y (a : Fin 4) : Bool := decide (a = 3)

/-- The constant query `Z a = false`. -/
def Z (_ : Fin 4) : Bool := false

/-- The constant query `T a = true`. -/
def T (_ : Fin 4) : Bool := true

theorem map_X (b : Bool) : ((law4.map X) b).toReal = 1 / 2 := by
  rw [PMF.toReal_map_apply_of_fintype, Fin.sum_univ_four]
  cases b <;> norm_num [law4_apply, X]

theorem map_Y (b : Bool) : ((law4.map Y) b).toReal = if b then 1 / 8 else 7 / 8 := by
  rw [PMF.toReal_map_apply_of_fintype, Fin.sum_univ_four]
  cases b <;> norm_num [law4_apply, Y]

theorem map_Z (b : Bool) : ((law4.map Z) b).toReal = if b then 0 else 1 := by
  rw [PMF.toReal_map_apply_of_fintype, Fin.sum_univ_four]
  cases b <;> norm_num [law4_apply, Z]

/-- The block `{X = 1} = {0}` carries the point mass: entropy `0`. -/
theorem blockEntropy_X_true : blockEntropy law4 X true = 0 := by
  rw [blockEntropy, Finset.sum_filter, Fin.sum_univ_four, map_X]
  norm_num [law4_apply, X]

/-- The block `{X = 0} = {1, 2, 3}` carries `(1/2, 1/4, 1/4)`: entropy `3/2`. -/
theorem blockEntropy_X_false : blockEntropy law4 X false = 3 / 2 := by
  rw [blockEntropy, Finset.sum_filter, Fin.sum_univ_four, map_X]
  norm_num [law4_apply, X, negMulLog]
  simp only [log_half, log_quarter]
  field_simp
  ring

/-- `H(Ω | X) = 3/4` and `R(Ω, X) = 7/4 - 3/4 = 1`, from the definitions. -/
theorem entropyReduction_X : featureConditionalEntropy law4 X = 3 / 4 ∧
    entropyReduction law4 X = 1 := by
  have h : featureConditionalEntropy law4 X = 3 / 4 := by
    rw [featureConditionalEntropy, Fintype.sum_bool, map_X, map_X, blockEntropy_X_true,
      blockEntropy_X_false]
    norm_num
  refine ⟨h, ?_⟩
  rw [entropyReduction, h, shannonEntropy_law4]
  norm_num

/-- The value `1` computed from the definitions is the value `-p₁ log₂ p₁ - (1 - p₁) log₂ (1 - p₁)`
at `p₁ = 1/2` that `entropyReduction_bool` gives. -/
example : entropyReduction law4 X = 1 ∧
    entropyReduction law4 X = -(1 / 2) * logb 2 (1 / 2) - (1 - 1 / 2) * logb 2 (1 - 1 / 2) := by
  obtain ⟨-, h2, h3⟩ := entropyReduction_bool law4 X
  rw [map_X] at h3
  refine ⟨entropyReduction_X.2, h2.trans h3⟩

/-- Directly: `-(1/2) log₂ (1/2) - (1/2) log₂ (1/2) = 1`. -/
example : -(1 / 2 : ℝ) * logb 2 (1 / 2) - (1 - 1 / 2) * logb 2 (1 - 1 / 2) = 1 := by
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, logb_inv, logb_self_eq_one one_lt_two]
  norm_num

/-- `R(Ω, Y) = h₂(1/8)`. -/
theorem entropyReduction_Y : entropyReduction law4 Y = binEntropy (1 / 8) / log 2 := by
  rw [entropyReduction_eq_shannonEntropy_map, shannonEntropy_eq_binEntropy_div_log_two, map_Y]
  norm_num

/-- `H(Ω | X) = (1 - p₁) H(Ω₀) + p₁ H(Ω₁)` with `p₁ = 1/2`, as `entropyReduction_bool` states. -/
example : featureConditionalEntropy law4 X =
    (1 - 1 / 2) * blockEntropy law4 X false + 1 / 2 * blockEntropy law4 X true := by
  have h := (entropyReduction_bool law4 X).1
  rw [map_X] at h
  simpa using h

/-- The queries `X` and `Y`, as a family indexed by `Bool`. -/
def XY (i : Bool) : Fin 4 → Bool := if i then X else Y

/-- `X` maximizes the entropy of the queries `X` and `Y`: `h₂(1/8) ≤ h₂(1/2) = 1`. -/
theorem XY_max (i : Bool) :
    shannonEntropy (law4.map (XY i)) ≤ shannonEntropy (law4.map (XY true)) := by
  have hX : shannonEntropy (law4.map X) = 1 := by
    rw [shannonEntropy_eq_binEntropy_div_log_two, map_X, one_div, binEntropy_two_inv,
      div_self (log_pos one_lt_two).ne']
  cases i
  · simp only [XY, Bool.false_eq_true, ite_false, ite_true, hX]
    rw [shannonEntropy_eq_binEntropy_div_log_two, div_le_one (log_pos one_lt_two)]
    exact binEntropy_le_log_two
  · rfl

/-- The maximum-entropy query `X` splits evenly (`0 ≤ 3/4`) and reduces the entropy most. -/
example : |((law4.map X) false).toReal - ((law4.map X) true).toReal| ≤
      |((law4.map Y) false).toReal - ((law4.map Y) true).toReal| ∧
    entropyReduction law4 Y ≤ entropyReduction law4 X :=
  maxEntropyQuery_optimal law4 XY (i₀ := true) XY_max false

/-- The split of `X` is balanced, that of `Y` is not: `|1/2 - 1/2| = 0 < 3/4 = |7/8 - 1/8|`. -/
example : |((law4.map X) false).toReal - ((law4.map X) true).toReal| = 0 ∧
    |((law4.map Y) false).toReal - ((law4.map Y) true).toReal| = 3 / 4 := by
  rw [map_X, map_X, map_Y, map_Y]
  norm_num [abs_of_pos]

/-- `R(Ω, Y) < 1 = R(Ω, X)`: the query `Y` is not a maximum-entropy query. -/
example : entropyReduction law4 Y < entropyReduction law4 X := by
  rw [entropyReduction_Y, entropyReduction_X.2, div_lt_one (log_pos one_lt_two)]
  exact binEntropy_lt_log_two.mpr (by norm_num)

/-- The constant query: its block `{Z = 1}` is empty, of entropy `0`, and `R(Ω, Z) = 0`. -/
example : ((law4.map Z) true).toReal = 0 ∧ blockEntropy law4 Z true = 0 ∧
    featureConditionalEntropy law4 Z = shannonEntropy law4 ∧ entropyReduction law4 Z = 0 := by
  have hblock : blockEntropy law4 Z true = 0 := by
    rw [blockEntropy, Finset.sum_filter, Fin.sum_univ_four]
    simp [Z]
  have hR : entropyReduction law4 Z = 0 := by
    rw [entropyReduction_eq_shannonEntropy_map, shannonEntropy_eq_binEntropy_div_log_two, map_Z]
    simp
  refine ⟨by rw [map_Z]; rfl, hblock, ?_, hR⟩
  rw [entropyReduction] at hR
  linarith

/-- The min-entropy bound for `law4`: `-log₂ (1/2) = 1 ≤ 7/4`. -/
example : -logb 2 (1 / 2) ≤ shannonEntropy law4 := by
  refine negLogb_le_shannonEntropy law4 fun c ↦ ?_
  rw [law4_apply]
  fin_cases c <;> norm_num

/-- The constant query `T`, with `p₁ = 1`: its block `{T = 0}` is empty, of entropy `0`, and
`R(Ω, T) = 0`. -/
example : ((law4.map T) true).toReal = 1 ∧ blockEntropy law4 T false = 0 ∧
    entropyReduction law4 T = 0 := by
  have hT (b : Bool) : ((law4.map T) b).toReal = if b then 1 else 0 := by
    rw [PMF.toReal_map_apply_of_fintype, Fin.sum_univ_four]
    cases b <;> norm_num [law4_apply, T]
  refine ⟨by rw [hT]; rfl, blockEntropy_eq_zero_of_toReal_map_eq_zero _ _ (by rw [hT]; rfl), ?_⟩
  obtain ⟨-, h2, h3⟩ := entropyReduction_bool law4 T
  rw [h2, h3, hT]
  simp

/-- `R(Ω, X) = 1` is the mutual information of the joint law of `(X, ω)`. -/
example : finiteMutualInformation (law4.map fun a ↦ (X a, a)) = 1 := by
  rw [← entropyReduction_eq_finiteMutualInformation, entropyReduction_X.2]

/-! ### Distinguished outcomes -/

/-- The fair law on `Bool`. -/
noncomputable def fair : PMF Bool :=
  lawOf (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by rw [Fintype.sum_bool]; norm_num)

/-- The law `(3/4, 1/4)` on `Bool`, with `P(true) = 3/4`. -/
noncomputable def biased : PMF Bool :=
  lawOf (fun b ↦ if b then 3 / 4 else 1 / 4) (fun b ↦ by cases b <;> norm_num)
    (by rw [Fintype.sum_bool]; norm_num)

theorem shannonEntropy_fair : shannonEntropy fair = 1 := by
  rw [shannonEntropy_eq_binEntropy_div_log_two, fair, lawOf_apply, one_div, binEntropy_two_inv,
    div_self (log_pos one_lt_two).ne']

/-- Boundary case `E = 1`: the fair law attains the bound `f(1) = 1/2`. -/
example : ∃ b, distinguishedBound (shannonEntropy fair) ≤ (fair b).toReal ∧
    distinguishedBound (shannonEntropy fair) = (fair b).toReal := by
  obtain ⟨b, hb⟩ := exists_distinguishedBound_le fair shannonEntropy_fair.le
  refine ⟨b, hb, ?_⟩
  rw [shannonEntropy_fair, distinguishedBound_examples.1, fair, lawOf_apply]
  norm_num

/-- For `(3/4, 1/4)`, of entropy `E = h₂(3/4) < 1`, the bound `f(E)` is exactly the largest
probability `3/4`. -/
example : shannonEntropy biased < 1 ∧ distinguishedBound (shannonEntropy biased) = 3 / 4 ∧
    (biased true).toReal = 3 / 4 := by
  have hH : shannonEntropy biased = binEntropy (3 / 4) / log 2 := by
    rw [shannonEntropy_eq_binEntropy_div_log_two, biased, lawOf_apply]
    norm_num
  have hlt : shannonEntropy biased < 1 := by
    rw [hH, div_lt_one (log_pos one_lt_two)]
    exact binEntropy_lt_log_two.mpr (by norm_num)
  refine ⟨hlt, ?_, by rw [biased, lawOf_apply]; norm_num⟩
  obtain ⟨-, -, huniq⟩ := distinguishedBound_spec (shannonEntropy_nonneg biased) hlt.le
  exact (huniq (3 / 4) ⟨by norm_num, by norm_num⟩ hH.symm).symm

/-- The values `f(1) = 0.5`, `0.8999 < f(0.469) < 0.9` and `0.95 < f(0.286) < 0.9501`. -/
example : distinguishedBound 1 = 0.5 ∧
    (0.8999 < distinguishedBound 0.469 ∧ distinguishedBound 0.469 < 0.9) ∧
    (0.95 < distinguishedBound 0.286 ∧ distinguishedBound 0.286 < 0.9501) :=
  distinguishedBound_examples

end MathlibExtTest.InformationTheory.EntropyReduction
