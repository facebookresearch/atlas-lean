/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.SoftScoreQuantization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Near-threshold and zero-weight checks

On the all-false word the selected weights are $3/10$ and $4/10$; both true-symbol weights
are zero. The score is $7/10$ and the norm is $1/2$. A slack of $39/100$ gives a winner by
$1/200$, but flooring the original weights loses both entries. A slack of $2/5$ gives equality,
so the strict real filter must reject even an integer-oracle candidate.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace SoftScoreQuantizationTest

open Cslib.CodingTheory.SoftScoreQuantization Finset

/-- **Two-position test table.**
At each binary position only the false letter has positive weight, $3/10$ at the first and
$4/10$ at the second.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(2), p. 269; the exercise asks for real-weight soft decoding; the binary
two-position table with positive weights 3/10 and 4/10 is a diagnostic chosen here. -/
noncomputable def table (i : Fin 2) (b : Bool) : ℝ :=
  if b then 0 else if i = 0 then 3 / 10 else 4 / 10

private abbrev x : Fin 2 → Bool := fun _ ↦ false
private lemma norm_table : weightNorm table = 1 / 2 := by
  have he : (∑ i, ∑ b, table i b ^ 2) = 1 / 4 := by
    norm_num [Fin.sum_univ_two, Fintype.sum_bool, table]
  rw [weightNorm, he]
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
  norm_num

private lemma nonneg_table (i : Fin 2) (b : Bool) : 0 ≤ table i b := by
  unfold table; split_ifs <;> norm_num

private lemma score_table : score table x = 7 / 10 := by norm_num [score, Fin.sum_univ_two, table]

example : (∀ i a, ⌊table i a⌋₊ = 0) ∧
    (1 + 39 / 100 : ℝ) * weightNorm table < score table x ∧
    score (integerTable 2 (39 / 100) table) x = 9 := by
  refine ⟨fun i a ↦ ?_, by rw [norm_table, score_table]; norm_num, ?_⟩
  · unfold table; split_ifs <;> norm_num
  · have hceil : ⌈(200 / 39 : ℝ)⌉₊ = 6 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
    have hB : scale 2 (39 / 100) = 7 := by norm_num [scale, hceil]
    have h₁ : ⌊(21 / 5 : ℝ)⌋₊ = 4 := (Nat.floor_eq_iff' (by decide)).mpr (by norm_num)
    have h₂ : ⌊(28 / 5 : ℝ)⌋₊ = 5 := (Nat.floor_eq_iff' (by decide)).mpr (by norm_num)
    norm_num [score, integerTable, Fin.sum_univ_two, hB, quantize, norm_table, table, h₁, h₂]

private noncomputable def oracle (_ : Fin 2 → Bool → ℕ) : Finset Bool := univ

example : false ∈ filteredList 2 (39 / 100) table (fun b _ ↦ b) (fun _ ↦ True) oracle ∧
    false ∉ filteredList 2 (2 / 5) table (fun b _ ↦ b) (fun _ ↦ True) oracle := by
  have hc (u : Fin 2 → Bool → ℕ) (b : Bool) : b ∈ oracle u := mem_univ _
  constructor <;> rw [mem_filteredList (by norm_num) table nonneg_table _ _ _
    (fun b _ _ ↦ hc _ b)] <;> norm_num [norm_table, score_table]

-- For k=1 a tiny positive value is retained even when its floor vanishes.
example : integerTable 1 (1 / 10) table 0 false = 1 ∧ integerTable 1 (1 / 10) table 0 true = 0 := by
  norm_num [integerTable, table]

-- Zero norm: even the indiscriminate oracle cannot create a strict real winner.
example : filteredList 2 1 (fun (_ : Fin 2) (_ : Bool) ↦ (0 : ℝ)) (fun b _ ↦ b)
    (fun _ ↦ True) oracle = ∅ := by
  classical
  ext b
  simp [filteredList, score, weightNorm]

end SoftScoreQuantizationTest
