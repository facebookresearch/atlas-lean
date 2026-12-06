/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.DependenceForestLaw

@[expose] public section

/-!
# Tests for products of pair tables along a dependence forest

* The star `X₁ ← X₀ → X₂` of binary variables, with fair laws and, on each edge, the table that
  puts `2 / 5` on each agreement and `1 / 10` on each disagreement: a value of the product from the
  definition, and the hypotheses of the main results met, so the product sums to `1`, the law of
  `X₁` is fair and the law of the edge `(X₀, X₂)` is its table.
* The quotient convention: with `X₀ = 1` almost surely, the row `0` of each table vanishes, the
  product vanishes wherever `x₀ = 0`, through a quotient `0 / 0`, and the main results still hold.
-/

open InformationTheory Finset

namespace MathlibExtTest.InformationTheory.DependenceForestLaw

/-- The star `X₁ ← X₀ → X₂`. -/
def star3 : DependenceForest (Fin 3) where
  parent i := if i = 0 then none else some 0
  rank i := i.val
  rank_lt i j h := by
    split_ifs at h with h0
    cases h
    exact Nat.pos_of_ne_zero fun h' ↦ h0 (Fin.ext h')

example : star3.parent 0 = none := rfl
example : star3.parent 2 = some 0 := rfl

/-- Fair laws. -/
noncomputable def fair : Fin 3 → Bool → ℝ := fun _ _ ↦ 1 / 2

/-- The table with fair marginals that puts `2 / 5` on each agreement. -/
noncomputable def agree : Fin 3 → Fin 3 → Bool → Bool → ℝ := fun _ _ a b ↦
  if a = b then 2 / 5 else 1 / 10

theorem fair_sum (i : Fin 3) : ∑ b, fair i b = 1 := by
  norm_num [fair]

theorem agree_nonneg (i j : Fin 3) (a b : Bool) : 0 ≤ agree j i a b := by
  unfold agree
  split_ifs <;> norm_num

theorem agree_sum_left (i j : Fin 3) (a : Bool) : ∑ b, agree j i a b = fair j a := by
  cases a <;> norm_num [agree, fair]

theorem agree_sum_right (i j : Fin 3) (b : Bool) : ∑ a, agree j i a b = fair i b := by
  cases b <;> norm_num [agree, fair]

/-- `P(1, 1, 0) = 1/2 · (2/5)/(1/2) · (1/10)/(1/2) = 2/25`. -/
example : star3.tableLaw fair agree ![true, true, false] = 2 / 25 := by
  norm_num [DependenceForest.tableLaw, Fin.prod_univ_three, star3, fair, agree]

example : ∑ x, star3.tableLaw fair agree x = 1 :=
  DependenceForest.sum_tableLaw fair_sum (fun i j _ ↦ agree_nonneg i j)
    (fun i j _ ↦ agree_sum_left i j) (fun i j _ ↦ agree_sum_right i j)

/-- `P(X₁ = 1) = 1 / 2`. -/
example : ∑ x, (if x 1 = true then 1 else 0) * star3.tableLaw fair agree x = 1 / 2 := by
  rw [DependenceForest.sum_mul_tableLaw (τ := star3) fair_sum (fun i j _ ↦ agree_nonneg i j)
    (fun i j _ ↦ agree_sum_left i j) (fun i j _ ↦ agree_sum_right i j) 1
    fun a ↦ if a = true then 1 else 0]
  norm_num [fair]

/-- `P(X₀ = 1, X₂ = 1) = 2 / 5`, the table's entry. -/
example :
    ∑ x, (if x 0 = true ∧ x 2 = true then 1 else 0) * star3.tableLaw fair agree x = 2 / 5 := by
  rw [DependenceForest.sum_mul_tableLaw_of_parent fair_sum (fun i j _ ↦ agree_nonneg i j)
    (fun i j _ ↦ agree_sum_left i j) (fun i j _ ↦ agree_sum_right i j)
    (rfl : star3.parent 2 = some 0) fun a b ↦ if a = true ∧ b = true then 1 else 0]
  norm_num [agree]

/-! ### A variable that is almost surely `1` -/

/-- `X₀ = 1` almost surely; the other variables are fair. -/
noncomputable def sure : Fin 3 → Bool → ℝ := fun i b ↦ if i = 0 then (if b then 1 else 0) else 1 / 2

/-- The table of `X₀ = 1` and an independent fair variable. -/
noncomputable def sureTable : Fin 3 → Fin 3 → Bool → Bool → ℝ := fun _ _ a _ ↦
  if a then 1 / 2 else 0

/-- The factors of `x₀ = 0` are `0` and `0 / 0 = 0`. -/
example : star3.tableLaw sure sureTable ![false, true, true] = 0 := by
  norm_num [DependenceForest.tableLaw, Fin.prod_univ_three, star3, sure, sureTable]

example : ∑ x, star3.tableLaw sure sureTable x = 1 := by
  refine DependenceForest.sum_tableLaw (fun i ↦ ?_) (fun i j _ a b ↦ ?_) (fun i j h a ↦ ?_)
    (fun i j h b ↦ ?_)
  · by_cases hi : i = 0 <;> norm_num [sure, hi]
  · unfold sureTable
    split_ifs <;> norm_num
  · have hj : j = 0 := by
      by_cases hi : i = 0 <;> simp [star3, hi] at h
      exact h.symm
    subst hj
    cases a <;> norm_num [sure, sureTable]
  · have hi : i ≠ 0 := by
      rintro rfl
      exact absurd h (by simp [star3])
    norm_num [sure, sureTable, hi]

end MathlibExtTest.InformationTheory.DependenceForestLaw
