/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.RandomMinimizerDensity
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the density of random minimizers via charged contexts

The fixtures use the alphabet `Fin 3`, window size `w = 3` and `k = 2`, so that a context has
`5` characters, `w + 1 = 4` `2`-mers and two windows of `3` `2`-mers each. The order `ord32`
reads a `2`-mer as a number in base `3`, first letter most significant.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.RandomMinimizerDensity

open Domains.Biology.ComputationalBiology.ModMinimizer
open Domains.Biology.ComputationalBiology.ForwardSchemeDensity
open Domains.Biology.ComputationalBiology.RandomMinimizerDensity
open scoped BigOperators

/-- The order on `2`-mers over `Fin 3` read in base `3`: `x ↦ 3 x₀ + x₁`. -/
noncomputable def ord32 : (Fin 2 → Fin 3) → ℝ := fun x => ((3 * (x 0 : ℕ) + (x 1 : ℕ) : ℕ) : ℝ)

/-- The minimizer with `w = 3`, `k = 2` and the order `ord32`. -/
noncomputable def mz : (Fin (3 + 2 - 1) → Fin 3) → Fin 3 :=
  minimizerScheme (w := 3) (k := 2) (by norm_num) ord32

/-- The context `0 0 2 1 2`: `2`-mers `00, 02, 21, 12` (values `0, 2, 7, 5`). -/
def cA : Fin (3 + 2) → Fin 3 := ![0, 0, 2, 1, 2]

/-- The context `2 2 1 0 0`: `2`-mers `22, 21, 10, 00` (values `8, 7, 3, 0`). -/
def cB : Fin (3 + 2) → Fin 3 := ![2, 2, 1, 0, 0]

/-- The context `2 1 0 2 2`: `2`-mers `21, 10, 02, 22` (values `7, 3, 2, 8`). -/
def cC : Fin (3 + 2) → Fin 3 := ![2, 1, 0, 2, 2]

/-- The context `2 0 1 0 1`: `2`-mers `20, 01, 10, 01` (values `6, 1, 3, 1`), whose smallest
`2`-mer `01` occurs at starts `1` and `3`. -/
def cD : Fin (3 + 2) → Fin 3 := ![2, 0, 1, 0, 1]

/-! ### Selections in the fixtures, computed from `minimizerPos_eq` -/

/-- In `0 0 2 1` the smallest `2`-mer `00` starts at `0`. -/
theorem mz_first_cA : (mz (firstWindow cA) : ℕ) = 0 := by
  refine minimizerPos_eq ord32 _ 0 (by norm_num) (fun z hz => ?_) (fun z hz hz0 => ?_)
  · have : z ≤ 2 := by omega
    interval_cases z <;> simp only [ord32, Nat.cast_le] <;> decide +revert
  · omega

/-- In `0 2 1 2` the smallest `2`-mer `02` starts at `0`, which is start `1` of `cA`. -/
theorem mz_second_cA : (mz (secondWindow cA) : ℕ) = 0 := by
  refine minimizerPos_eq ord32 _ 0 (by norm_num) (fun z hz => ?_) (fun z hz hz0 => ?_)
  · have : z ≤ 2 := by omega
    interval_cases z <;> simp only [ord32, Nat.cast_le] <;> decide +revert
  · omega

/-- In `2 2 1 0` the smallest `2`-mer `10` starts at `2`. -/
theorem mz_first_cB : (mz (firstWindow cB) : ℕ) = 2 := by
  refine minimizerPos_eq ord32 _ 2 (by norm_num) (fun z hz => ?_) (fun z hz hz2 => ?_)
  · have : z ≤ 2 := by omega
    interval_cases z <;> simp only [ord32, Nat.cast_le] <;> decide +revert
  · interval_cases z <;> simp only [ord32, Nat.cast_lt] <;> decide +revert

/-- In `2 1 0 0` the smallest `2`-mer `00` is the last one, at start `2 = w - 1`. -/
theorem mz_second_cB : (mz (secondWindow cB) : ℕ) = 2 := by
  refine minimizerPos_eq ord32 _ 2 (by norm_num) (fun z hz => ?_) (fun z hz hz2 => ?_)
  · have : z ≤ 2 := by omega
    interval_cases z <;> simp only [ord32, Nat.cast_le] <;> decide +revert
  · interval_cases z <;> simp only [ord32, Nat.cast_lt] <;> decide +revert

/-- In `2 1 0 2` the smallest `2`-mer `02` starts at `2`. -/
theorem mz_first_cC : (mz (firstWindow cC) : ℕ) = 2 := by
  refine minimizerPos_eq ord32 _ 2 (by norm_num) (fun z hz => ?_) (fun z hz hz2 => ?_)
  · have : z ≤ 2 := by omega
    interval_cases z <;> simp only [ord32, Nat.cast_le] <;> decide +revert
  · interval_cases z <;> simp only [ord32, Nat.cast_lt] <;> decide +revert

/-- In `1 0 2 2` the smallest `2`-mer `02` starts at `1`, which is start `2` of `cC`. -/
theorem mz_second_cC : (mz (secondWindow cC) : ℕ) = 1 := by
  refine minimizerPos_eq ord32 _ 1 (by norm_num) (fun z hz => ?_) (fun z hz hz1 => ?_)
  · have : z ≤ 2 := by omega
    interval_cases z <;> simp only [ord32, Nat.cast_le] <;> decide +revert
  · interval_cases z
    simp only [ord32, Nat.cast_lt]
    decide +revert

/-- In `2 0 1 0` the smallest `2`-mer `01` starts at `1`. -/
theorem mz_first_cD : (mz (firstWindow cD) : ℕ) = 1 := by
  refine minimizerPos_eq ord32 _ 1 (by norm_num) (fun z hz => ?_) (fun z hz hz1 => ?_)
  · have : z ≤ 2 := by omega
    interval_cases z <;> simp only [ord32, Nat.cast_le] <;> decide +revert
  · interval_cases z
    simp only [ord32, Nat.cast_lt]
    decide +revert

/-- In `0 1 0 1` the `2`-mer `01` occurs at starts `0` and `2`; ties go to the left, so the
start `0` is selected, not the last `2`-mer at start `2 = w - 1`. -/
theorem mz_second_cD : (mz (secondWindow cD) : ℕ) = 0 := by
  refine minimizerPos_eq ord32 _ 0 (by norm_num) (fun z hz => ?_) (fun z hz hz0 => ?_)
  · have : z ≤ 2 := by omega
    interval_cases z <;> simp only [ord32, Nat.cast_le] <;> decide +revert
  · omega

/-- The leftmost smallest `2`-mer of the context `cB` is its last one, at start `w = 3`. -/
theorem minimizerPos_cB : minimizerPos ord32 cB = 3 := by
  refine minimizerPos_eq ord32 _ 3 (by norm_num) (fun z hz => ?_) (fun z hz hz3 => ?_)
  · have : z ≤ 3 := by omega
    interval_cases z <;> simp only [ord32, Nat.cast_le] <;> decide +revert
  · interval_cases z <;> simp only [ord32, Nat.cast_lt] <;> decide +revert

/-- The leftmost smallest `2`-mer of the context `cD` starts at `1`, although the last `2`-mer
of `cD` has the same value. -/
theorem minimizerPos_cD : minimizerPos ord32 cD = 1 := by
  refine minimizerPos_eq ord32 _ 1 (by norm_num) (fun z hz => ?_) (fun z hz hz1 => ?_)
  · have : z ≤ 3 := by omega
    interval_cases z <;> simp only [ord32, Nat.cast_le] <;> decide +revert
  · interval_cases z
    simp only [ord32, Nat.cast_lt]
    decide +revert

/-! ### Charged contexts, directly from the definition -/

/-- `cA` is charged: its windows select starts `0` and `0 + 1 = 1` of `cA`. -/
theorem charged_cA : Charged mz cA := by
  change (mz (firstWindow cA) : ℕ) ≠ mz (secondWindow cA) + 1
  rw [mz_first_cA, mz_second_cA]
  decide

/-- `cB` is charged: its windows select starts `2` and `2 + 1 = 3` of `cB`. -/
theorem charged_cB : Charged mz cB := by
  change (mz (firstWindow cB) : ℕ) ≠ mz (secondWindow cB) + 1
  rw [mz_first_cB, mz_second_cB]
  decide

/-- `cC` is not charged: both windows select start `2` of `cC`. -/
theorem not_charged_cC : ¬ Charged mz cC := by
  change ¬ (mz (firstWindow cC) : ℕ) ≠ mz (secondWindow cC) + 1
  rw [mz_first_cC, mz_second_cC]
  decide

/-- `cD` is not charged: both windows select start `1` of `cD`. -/
theorem not_charged_cD : ¬ Charged mz cD := by
  change ¬ (mz (firstWindow cD) : ℕ) ≠ mz (secondWindow cD) + 1
  rw [mz_first_cD, mz_second_cD]
  decide

/-! ### Lemma 1 on the fixtures -/

/-- In `cA` the first window selects its first `2`-mer, and the lemma gives a charged context. -/
example : Charged mz cA :=
  (charged_minimizerScheme_iff _ ord32 cA).2 (Or.inl mz_first_cA)

/-- In `cB` only the second window's selection is extreme: its last `2`-mer, at `w - 1 = 2`. -/
example : Charged mz cB ∧ (mz (firstWindow cB) : ℕ) ≠ 0 :=
  ⟨(charged_minimizerScheme_iff _ ord32 cB).2 (Or.inr mz_second_cB), by rw [mz_first_cB]; decide⟩

/-- The lemma recovers the extreme selection that makes `cB` charged. -/
example : (mz (firstWindow cB) : ℕ) = 0 ∨ (mz (secondWindow cB) : ℕ) = 3 - 1 :=
  (charged_minimizerScheme_iff _ ord32 cB).1 charged_cB

/-- `cC` selects neither extreme `2`-mer, so the lemma says it is not charged. -/
example : ¬ Charged mz cC := fun h => by
  rcases (charged_minimizerScheme_iff _ ord32 cC).1 h with h0 | h1
  · exact absurd (mz_first_cC.symm.trans h0) (by decide)
  · exact absurd (mz_second_cC.symm.trans h1) (by decide)

/-- `cD`: the last `2`-mer ties with the smallest one but is not selected, so `cD` is not
charged. -/
example : ¬ Charged mz cD := fun h => by
  rcases (charged_minimizerScheme_iff _ ord32 cD).1 h with h0 | h1
  · exact absurd (mz_first_cD.symm.trans h0) (by decide)
  · exact absurd (mz_second_cD.symm.trans h1) (by decide)

/-- From the context side: the leftmost smallest `2`-mer of `cB` is the last one, at `w = 3`. -/
example : Charged mz cB :=
  (charged_minimizerScheme_iff_minimizerPos _ ord32 cB).2 (Or.inr minimizerPos_cB)

/-- The context form of the lemma recovers the start of the smallest `2`-mer of `cA`. -/
example : minimizerPos ord32 cA = 0 ∨ minimizerPos ord32 cA = 3 :=
  (charged_minimizerScheme_iff_minimizerPos _ ord32 cA).1 charged_cA

/-- In `cD` the smallest `2`-mer starts at `1`, neither `0` nor `w = 3`, so `cD` is not
charged. -/
example : ¬ Charged mz cD := fun h => by
  rcases (charged_minimizerScheme_iff_minimizerPos _ ord32 cD).1 h with h0 | h1
  · rw [minimizerPos_cD] at h0
    exact absurd h0 (by decide)
  · rw [minimizerPos_cD] at h1
    exact absurd h1 (by decide)

/-! ### Uniformly random orders -/

/-- The four `2`-mers `21, 10, 02, 22` of `cC` are distinct. -/
theorem not_hasRepeatedTmer_cC : ¬ HasRepeatedTmer cC 2 := by
  rintro ⟨x, y, hx, hy, hne, heq⟩
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have hx' : x ≤ 3 := by omega
  have hy' : y ≤ 3 := by omega
  interval_cases x <;> interval_cases y <;> simp_all [tmer, cC]

/-- The `2`-mer `01` repeats in `cD`. -/
example : HasRepeatedTmer cD 2 :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num, by funext j; fin_cases j <;> rfl⟩

/-- Under a uniformly random order each of the `4` `2`-mers of `cC`, for instance the one at
start `2`, is the smallest with probability `1 / 4`. -/
example : 𝔼 π : Equiv.Perm (Fin 2 → Fin 3),
    (if minimizerPos (randomOrder π) cC = 2 then (1 : ℝ) else 0) = 1 / 4 := by
  rw [expect_minimizerPos_eq cC not_hasRepeatedTmer_cC (by norm_num)]
  norm_num

/-- For `t = 1` and the string `0 1 2` of `n = 3` distinct letters there are `n + 1 - t = 3`
`1`-mers, each the smallest with probability `1 / 3`; here the one at start `0`. -/
example : 𝔼 π : Equiv.Perm (Fin 1 → Fin 3),
    (if minimizerPos (randomOrder π) (![0, 1, 2] : Fin 3 → Fin 3) = 0 then (1 : ℝ) else 0) =
      1 / 3 := by
  have hs : ¬ HasRepeatedTmer (![0, 1, 2] : Fin 3 → Fin 3) 1 := by
    rintro ⟨x, y, hx, hy, hne, heq⟩
    have h0 := congrFun heq 0
    have hx' : x ≤ 2 := by omega
    have hy' : y ≤ 2 := by omega
    interval_cases x <;> interval_cases y <;> simp_all [tmer]
  rw [expect_minimizerPos_eq _ hs (by norm_num)]
  norm_num

open scoped Classical in
/-- Under a uniformly random order the context `cC`, whose `2`-mers are distinct, is charged with
probability `2 / (3 + 1) = 1 / 2`. -/
example : 𝔼 π : Equiv.Perm (Fin 2 → Fin 3),
    (if Charged (minimizerScheme (w := 3) (k := 2) (by norm_num) (randomOrder π)) cC then
      (1 : ℝ) else 0) = 1 / 2 := by
  rw [expect_charged_of_not_hasRepeatedTmer _ cC not_hasRepeatedTmer_cC]
  norm_num

/-- The context `0 0 1 1 2 2` of `4 + 2` characters has the five distinct `2`-mers
`00, 01, 11, 12, 22`. -/
theorem not_hasRepeatedTmer_cE :
    ¬ HasRepeatedTmer (![0, 0, 1, 1, 2, 2] : Fin (4 + 2) → Fin 3) 2 := by
  rintro ⟨x, y, hx, hy, hne, heq⟩
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have hx' : x ≤ 4 := by omega
  have hy' : y ≤ 4 := by omega
  interval_cases x <;> interval_cases y <;> simp_all [tmer]

open scoped Classical in
/-- For `w = 4`, where `2 / (w + 1) = 2/5` differs from the probability `3/5` of not being
charged, the context `0 0 1 1 2 2`, whose `2`-mers are distinct, is charged with probability
`2/5`. -/
example : 𝔼 π : Equiv.Perm (Fin 2 → Fin 3),
    (if Charged (minimizerScheme (w := 4) (k := 2) (by norm_num) (randomOrder π))
      (![0, 0, 1, 1, 2, 2] : Fin (4 + 2) → Fin 3) then (1 : ℝ) else 0) = 2 / 5 := by
  rw [expect_charged_of_not_hasRepeatedTmer _ _ not_hasRepeatedTmer_cE]
  norm_num

/-! ### Density of the random minimizer -/

/-- The random minimizer with `w = 3`, `k = 2` over `Fin 3` has as density the average
charged-context probability. -/
example : HasRandomDensity
    (fun π : Equiv.Perm (Fin 2 → Fin 3) => minimizerScheme (w := 3) (k := 2) (by norm_num)
      (randomOrder π))
    (𝔼 π : Equiv.Perm (Fin 2 → Fin 3),
      uniformProb (3 + 2) (Charged (minimizerScheme (w := 3) (k := 2) (by norm_num)
        (randomOrder π)))) :=
  hasRandomDensity_minimizerScheme _

/-- For `w = 3`, `k = 4` over `Fin 3`, a repeated `4`-mer in a context has probability at most
`(w + 1)² / 3⁴ = 16/81`, so the charged-context probability is at least
`(1 - 16/81) · 2/4 = 65/162` and at most `16/81 + 1/2 = 113/162`. -/
example : (65 / 162 : ℝ) ≤ 𝔼 π : Equiv.Perm (Fin 4 → Fin 3),
      uniformProb (3 + 4) (Charged (minimizerScheme (w := 3) (k := 4) (by norm_num)
        (randomOrder π))) ∧
    𝔼 π : Equiv.Perm (Fin 4 → Fin 3),
      uniformProb (3 + 4) (Charged (minimizerScheme (w := 3) (k := 4) (by norm_num)
        (randomOrder π))) ≤ 113 / 162 := by
  obtain ⟨hlo, hhi⟩ := expect_uniformProb_charged_bounds (α := Fin 3) (w := 3) (k := 4)
    (by norm_num)
  have hP := uniformProb_hasRepeatedTmer_le (α := Fin 3) (3 + 4) 4
  have hP0 : 0 ≤ uniformProb (3 + 4) (fun c : Fin (3 + 4) → Fin 3 => HasRepeatedTmer c 4) := by
    unfold uniformProb
    positivity
  norm_num at hP hlo hhi ⊢
  constructor <;> nlinarith

/-- For `σ = 2`, `ε = 1`, `w = 1` and `k = 5 > 4 log₂ 2`, a context of `6` characters has a
repeated `5`-mer with probability at most `2 ^ (-2) = 1/4`. -/
example : uniformProb (1 + 5) (fun c : Fin (1 + 5) → Fin 2 => HasRepeatedTmer c 5) ≤ 1 / 4 := by
  have hk : (3 + 1) * Real.logb (Fintype.card (Fin 2)) (1 + 1 : ℕ) < (5 : ℕ) := by
    norm_num [Real.logb_self_eq_one]
  have h := uniformProb_hasRepeatedTmer_context_le (by simp) hk
  have h4 : (((1 : ℕ) : ℝ) + 1) ^ (-(1 + (1 : ℝ))) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), show (1 + 1 : ℝ) = 2 by norm_num, Nat.cast_one,
      show (1 + 1 : ℝ) = 2 by norm_num, Real.rpow_two]
    norm_num
  exact h.trans h4.le

/-- Theorem 3 for `σ = 2` and `ε = 1`, with `δ = 1`. -/
example : ∃ W₀ : ℕ, ∀ w k : ℕ, ∀ hw : 0 < w, W₀ ≤ w →
    (3 + 1) * Real.logb (Fintype.card (Fin 2)) (w + 1 : ℕ) < k →
    ∃ d, HasRandomDensity
        (fun π : Equiv.Perm (Fin k → Fin 2) => minimizerScheme (k := k) hw (randomOrder π)) d ∧
      |d - 2 / ((w : ℝ) + 1)| ≤ 1 / w :=
  randomMinimizer_density (by simp) one_pos 1 one_pos

/-- The little-o form and the density factor for `σ = 2` and `ε = 1`. -/
example (k : ℕ → ℕ) (d : ℕ → ℝ)
    (hk : ∀ w, (3 + 1) * Real.logb (Fintype.card (Fin 2)) (w + 1 : ℕ) < k w)
    (hd : ∀ w (hw : 0 < w), HasRandomDensity
      (fun π : Equiv.Perm (Fin (k w) → Fin 2) => minimizerScheme (k := k w) hw (randomOrder π))
        (d w)) :
    (fun w : ℕ => d w - 2 / ((w : ℝ) + 1)) =o[Filter.atTop] (fun w : ℕ => 1 / (w : ℝ)) ∧
      Filter.Tendsto (fun w : ℕ => d w * ((w : ℝ) + 1)) Filter.atTop (nhds 2) :=
  ⟨randomMinimizer_density_isLittleO (by simp) one_pos k d hk hd,
    tendsto_randomMinimizer_densityFactor (by simp) one_pos k d hk hd⟩

end DomainsTest.Biology.ComputationalBiology.RandomMinimizerDensity
