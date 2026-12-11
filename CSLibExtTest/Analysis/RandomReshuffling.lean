/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Analysis.RandomReshuffling
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for the conditional law of the next reshuffling order

On two labels and two epochs with a constant objective, the next order has conditional
probability `1 / 2`, both at the first epoch (empty history) and after a one-epoch history.
-/

@[expose] public section

open Cslib.MachineLearning (randomReshuffling randomReshuffling_law_apply)
open RandomReshuffling (orderPrefix)

namespace CSLibExtTest.Analysis.RandomReshuffling

open scoped ENNReal

/-- Constant test objective on two labels. -/
def testFun : Fin 2 → (Fin 1 → ℝ) → ℝ := fun _ _ => 0

/-- The constant test objective is differentiable. -/
theorem testFun_diff : ∀ k, Differentiable ℝ (testFun k) :=
  fun _ => differentiable_const 0

/-- Test initial point. -/
def testStart : Fin 1 → ℝ := 0

/-- Consistent starts and traces exist for every order history of the test run. -/
private theorem test_consistent
    (E : (Fin 1 → ℝ) → Equiv.Perm (Fin 2) → Fin (2 + 1) → (Fin 1 → ℝ))
    (π : Fin 2 → Equiv.Perm (Fin 2)) :
    ∃ xs : Fin (2 + 1) → Fin 1 → ℝ, ∃ ys : Fin 2 → Fin (2 + 1) → Fin 1 → ℝ,
      xs 0 = testStart ∧ ∀ t : Fin 2,
        ys t = E (xs t.castSucc) (π t) ∧ xs t.succ = ys t (Fin.last 2) := by
  let xs : Fin (2 + 1) → Fin 1 → ℝ :=
    Fin.induction (motive := fun _ => Fin 1 → ℝ) testStart
      (fun t ih => E ih (π t) (Fin.last 2))
  let ys : Fin 2 → Fin (2 + 1) → Fin 1 → ℝ := fun t => E (xs t.castSucc) (π t)
  have hxs0 : xs 0 = testStart := by
    change Fin.induction (motive := fun _ => Fin 1 → ℝ) testStart
      (fun t ih => E ih (π t) (Fin.last 2)) 0 = testStart
    exact Fin.induction_zero _ _
  have hstep : ∀ t : Fin 2, xs t.succ = E (xs t.castSucc) (π t) (Fin.last 2) := by
    intro t
    change Fin.induction (motive := fun _ => Fin 1 → ℝ) testStart
      (fun t ih => E ih (π t) (Fin.last 2)) t.succ = E (xs t.castSucc) (π t) (Fin.last 2)
    exact Fin.induction_succ _ _ t
  exact ⟨xs, ys, hxs0, fun t => ⟨rfl, hstep t⟩⟩

/-- Every order extending a past history of the test run witnesses its positivity. -/
private theorem test_pos (t : Fin 2) (history : Fin t.val → Equiv.Perm (Fin 2))
    (ω : Fin 2 → Equiv.Perm (Fin 2)) (hω : orderPrefix 2 2 ω t.castSucc = history) :
    0 < PMF.map (fun ω : Fin 2 → Equiv.Perm (Fin 2) => orderPrefix 2 2 ω t.castSucc)
      (PMF.map Prod.fst (randomReshuffling testFun testFun_diff 1 one_pos testStart 2).val.law)
      history := by
  obtain ⟨xs, ys, hxs0, hcons⟩ :=
    test_consistent (randomReshuffling testFun testFun_diff 1 one_pos testStart 2).val.epoch ω
  have hmem : (ω, xs, ys) ∈
      (randomReshuffling testFun testFun_diff 1 one_pos testStart 2).val.law.support := by
    rw [PMF.mem_support_iff, randomReshuffling_law_apply, ite_eq_left ⟨hxs0, hcons⟩,
      ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.natCast_ne_top _
  have hmem2 : ω ∈
      (PMF.map Prod.fst
        (randomReshuffling testFun testFun_diff 1 one_pos testStart 2).val.law).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨(ω, xs, ys), hmem, rfl⟩
  have hmem3 : history ∈ (PMF.map
      (fun ω : Fin 2 → Equiv.Perm (Fin 2) => orderPrefix 2 2 ω t.castSucc)
      (PMF.map Prod.fst
        (randomReshuffling testFun testFun_diff 1 one_pos testStart 2).val.law)).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨ω, hmem2, hω⟩
  rw [pos_iff_ne_zero]
  exact (PMF.mem_support_iff _ _).mp hmem3

/-- After one epoch, the next of two orders has conditional probability `1 / 2`. -/
theorem cond_prob_after_one : PMF.map
    (fun ω : Fin 2 → Equiv.Perm (Fin 2) => (orderPrefix 2 2 ω (1 : Fin 2).castSucc, ω 1))
    (PMF.map Prod.fst (randomReshuffling testFun testFun_diff 1 one_pos testStart 2).val.law)
    ((fun _ => 1), Equiv.swap 0 1) /
  PMF.map (fun ω : Fin 2 → Equiv.Perm (Fin 2) => orderPrefix 2 2 ω (1 : Fin 2).castSucc)
    (PMF.map Prod.fst (randomReshuffling testFun testFun_diff 1 one_pos testStart 2).val.law)
    (fun _ => 1)
  = (2 : ℝ≥0∞)⁻¹ := by
  have hω : orderPrefix 2 2
      (fun i => if h : i.val < (1 : Fin 2).val then ((fun _ => 1) : Fin (1 : Fin 2).val → Equiv.Perm (Fin 2)) ⟨i.val, h⟩
        else Equiv.swap 0 1) (1 : Fin 2).castSucc = (fun _ => 1) := by
    funext j
    simp only [orderPrefix]
    have hj : j.val < (1 : Fin 2).val := j.isLt
    rw [dite_eq_left hj]
  have hpos := test_pos 1 (fun _ => 1)
    (fun i => if h : i.val < (1 : Fin 2).val then ((fun _ => 1) : Fin (1 : Fin 2).val → Equiv.Perm (Fin 2)) ⟨i.val, h⟩
      else Equiv.swap 0 1) hω
  have h := RandomReshuffling.epoch_iteration 2 1 2 testFun testFun_diff 1 one_pos testStart
    1 (fun _ => 1) hpos (Equiv.swap 0 1)
  have hfact : ((Nat.factorial 2 : ℕ) : ℝ≥0∞) = 2 := by norm_num
  rw [hfact] at h
  exact h

/-- At the first epoch, the order `Equiv.swap 0 1` has conditional probability `1 / 2`. -/
theorem cond_prob_first : PMF.map
    (fun ω : Fin 2 → Equiv.Perm (Fin 2) => (orderPrefix 2 2 ω (0 : Fin 2).castSucc, ω 0))
    (PMF.map Prod.fst (randomReshuffling testFun testFun_diff 1 one_pos testStart 2).val.law)
    ((fun j => Fin.elim0 j), Equiv.swap 0 1) /
  PMF.map (fun ω : Fin 2 → Equiv.Perm (Fin 2) => orderPrefix 2 2 ω (0 : Fin 2).castSucc)
    (PMF.map Prod.fst (randomReshuffling testFun testFun_diff 1 one_pos testStart 2).val.law)
    (fun j => Fin.elim0 j)
  = (2 : ℝ≥0∞)⁻¹ := by
  have hω : orderPrefix 2 2 (fun _ => Equiv.swap 0 1) (0 : Fin 2).castSucc =
      (fun j => Fin.elim0 j) := by
    funext j
    exact Fin.elim0 j
  have hpos := test_pos 0 (fun j => Fin.elim0 j) (fun _ => Equiv.swap 0 1) hω
  have h := RandomReshuffling.epoch_iteration 2 1 2 testFun testFun_diff 1 one_pos testStart
    0 (fun j => Fin.elim0 j) hpos (Equiv.swap 0 1)
  have hfact : ((Nat.factorial 2 : ℕ) : ℝ≥0∞) = 2 := by norm_num
  rw [hfact] at h
  exact h

end CSLibExtTest.Analysis.RandomReshuffling
