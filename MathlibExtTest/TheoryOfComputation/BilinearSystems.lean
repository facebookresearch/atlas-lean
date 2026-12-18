/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.BilinearSystems
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for bilinear systems and their growth rate

The main example is the doubled coordinatewise product on `ℝ²` with starting vector `(1, 3)`.
Its coefficients are `2` on the diagonal `i = j = k` and `0` elsewhere. The tests use every
conjunct of `BilinearSystemsWanted.bilinear_systems_growth_rate`: the coefficient sum, the
finiteness and size facts about combinations, both directions of the nonnegativity,
rationality and zero-production criteria, and the growth-rate statements in the positive
setting. A second system, whose operation is zero, produces the zero vector.
-/

namespace BilinearSystemsTest

open BilinearGrowth BilinearSystemsWanted Filter

/-- The doubled coordinatewise product on `ℝ²`, starting from `(1, 3)`. -/
noncomputable def doubling : System (Fin 2) where
  mul := 2 • ContinuousLinearMap.mul ℝ (Fin 2 → ℝ)
  seed := ![1, 3]

/-- The zero operation on `ℝ²`, starting from `(1, 3)`. -/
noncomputable def annihilating : System (Fin 2) where
  mul := 0
  seed := ![1, 3]

theorem doubling_mul_apply (x y : Fin 2 → ℝ) (k : Fin 2) :
    doubling.mul x y k = 2 * (x k * y k) := by
  simp [doubling]

theorem doubling_seed_pos (k : Fin 2) : 0 < doubling.seed k := by
  fin_cases k <;> simp [doubling]

theorem coefficient_doubling (i j k : Fin 2) :
    coefficient doubling i j k = if i = k ∧ j = k then 2 else 0 := by
  simp only [coefficient, doubling_mul_apply, Pi.single_apply]
  by_cases hi : i = k
  · subst hi
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  · simp [hi, Ne.symm hi]

/-- The coefficient sum recovers the doubled coordinatewise product. -/
example (x y : Fin 2 → ℝ) : doubling.mul x y 1 = 2 * x 1 * y 1 := by
  rw [(bilinear_systems_growth_rate doubling).1 x y 1]
  simp [Fin.sum_univ_two, coefficient_doubling]

/-- Combinations of four starting vectors form a finite nonempty set, bracketings with four
leaves have three internal nodes, and the largest entry is attained. -/
example : (combinations doubling 4).Finite ∧ (combinations doubling 4).Nonempty ∧
    (∀ t : BinaryTree Unit, t.numLeaves = 4 → t.numNodes = 3) ∧
    doubling.largestEntry 3 ∈ doubling.entries 3 ∧
    ∀ a ∈ doubling.entries 3, a ≤ doubling.largestEntry 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := (bilinear_systems_growth_rate doubling).2.1 3
  exact ⟨h1, h2, h3, h4.1, h4.2⟩

theorem doubling_isNonnegative : doubling.IsNonnegative :=
  (bilinear_systems_growth_rate doubling).2.2.1.2
    ⟨fun i j k => by rw [coefficient_doubling]; split_ifs <;> norm_num,
      fun k => (doubling_seed_pos k).le⟩

theorem doubling_isPositive : doubling.IsPositive :=
  ⟨doubling_isNonnegative, doubling_seed_pos⟩

/-- Nonnegativity of the system gives nonnegative coefficients. -/
example (i j k : Fin 2) : 0 ≤ coefficient doubling i j k :=
  ((bilinear_systems_growth_rate doubling).2.2.1.1 doubling_isNonnegative).1 i j k

theorem doubling_rationalData : RationalData doubling :=
  (bilinear_systems_growth_rate doubling).2.2.2.1.2
    ⟨fun i j k => if i = k ∧ j = k then 2 else 0, ![1, 3],
      fun i j k => by rw [coefficient_doubling]; split_ifs with h <;> simp [h],
      fun k => by fin_cases k <;> simp [doubling]⟩

/-- Rational data are represented by rational coefficient and starting-vector functions. -/
example : ∃ (c : Fin 2 → Fin 2 → Fin 2 → ℚ) (s : Fin 2 → ℚ),
    (∀ i j k, coefficient doubling i j k = (c i j k : ℝ)) ∧
      ∀ k, doubling.seed k = (s k : ℝ) :=
  (bilinear_systems_growth_rate doubling).2.2.2.1.1 doubling_rationalData

theorem doubling_eval_pos (t : BinaryTree Unit) (k : Fin 2) : 0 < doubling.eval t k := by
  induction t with
  | nil => exact doubling_seed_pos k
  | node _ l r hl hr =>
    change 0 < doubling.mul (doubling.eval l) (doubling.eval r) k
    rw [doubling_mul_apply]
    exact mul_pos two_pos (mul_pos hl hr)

/-- The doubled product never produces the zero vector. -/
example : ¬ doubling.CanProduceZero := by
  rw [(bilinear_systems_growth_rate doubling).2.2.2.2.1]
  rintro ⟨n, -, t, -, ht⟩
  have h := doubling_eval_pos t 0
  rw [ht] at h
  exact lt_irrefl _ h

/-- The zero operation produces the zero vector from two starting vectors. -/
example : annihilating.CanProduceZero :=
  (bilinear_systems_growth_rate annihilating).2.2.2.2.1.2
    ⟨2, two_pos, .node () .nil .nil, rfl, rfl⟩

/-- In the positive setting the roots are bounded, the growth rate is nonnegative, and the roots
converge to it. -/
example : BddAbove (Set.range doubling.rootEntry) ∧ 0 ≤ doubling.growthRate ∧
    Tendsto doubling.rootEntry atTop (nhds doubling.growthRate) := by
  obtain ⟨h1, h2, h3⟩ := (bilinear_systems_growth_rate doubling).2.2.2.2.2 doubling_isNonnegative
  exact ⟨h1, h2, h3 doubling_isPositive⟩

/-- The zero operation is positive as well, so its roots also converge. -/
example : Tendsto annihilating.rootEntry atTop (nhds annihilating.growthRate) := by
  have hseed : ∀ k, 0 < annihilating.seed k := fun k => by fin_cases k <;> simp [annihilating]
  have hN : annihilating.IsNonnegative :=
    ⟨fun k => (hseed k).le, fun x y _ _ => by simp [annihilating]⟩
  exact ((bilinear_systems_growth_rate annihilating).2.2.2.2.2 hN).2.2 ⟨hN, hseed⟩

end BilinearSystemsTest
