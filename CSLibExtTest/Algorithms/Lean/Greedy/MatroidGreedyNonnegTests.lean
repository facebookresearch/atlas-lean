/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.MatroidGreedyNonneg
public meta import CSLibExt.Algorithms.Lean.Greedy.MatroidGreedyNonneg
public import Mathlib.Combinatorics.Matroid.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for greedy with nonnegative real weights

On the uniform matroid of rank two on `Fin 3` (`uniformTwoThree`), the weights
`√2, 1/2, 1/3` are not integers, and `√2` is irrational, so neither `matroidGreedy_optimal` nor
`matroidGreedy_int_optimal` applies. The greedy scan of `[0, 1, 2]` returns `{0, 1}`, and
`matroidGreedy_real_optimal` shows that it is a base of weight `√2 + 1/2` that beats every
independent set, for instance `{1, 2}` of weight `5/6`. The nonnegativity hypothesis is needed:
on the free matroid on `Unit` with weight `-1/2`, greedy returns `{()}` and `∅` weighs more.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.Greedy.MatroidGreedyNonnegTests

open Cslib.Algorithms.Lean.TimeM

/-- The oracle accepting the sets of at most two elements of `Fin 3`. -/
def atMostTwo (S : Finset (Fin 3)) : Bool := decide (S.card ≤ 2)

/-- The uniform matroid of rank two on `Fin 3`: the sets of at most two elements. -/
def uniformTwoThree : Matroid (Fin 3) :=
  (IndepMatroid.ofFinset Set.univ (fun I : Finset (Fin 3) => I.card ≤ 2) (by simp)
    (fun _ _ hJ hIJ => (Finset.card_le_card hIJ).trans hJ)
    (fun I J hI hJ hlt => by
      obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨e, heJ, heI, by rw [Finset.card_insert_of_notMem heI]; omega⟩)
    (fun _ _ => Set.subset_univ _)).matroid

/-- `atMostTwo` decides independence in `uniformTwoThree`. -/
theorem atMostTwo_iff : ∀ S, atMostTwo S = true ↔ uniformTwoThree.Indep ↑S := by
  intro S
  simp only [uniformTwoThree, IndepMatroid.matroid_Indep, atMostTwo, decide_eq_true_eq]
  exact (IndepMatroid.ofFinset_indep (α := Fin 3) Set.univ
    (fun I : Finset (Fin 3) => I.card ≤ 2) _ _ _ _ (I := S)).symm

/-- Weights `√2, 1/2, 1/3`. -/
noncomputable def realWeight : Fin 3 → ℝ
  | 0 => √2
  | 1 => 1 / 2
  | 2 => 1 / 3

theorem one_lt_sqrt_two : (1 : ℝ) < √2 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The weight of `0` is irrational and the other two are not integers. -/
theorem realWeight_nonintegral :
    Irrational (realWeight 0) ∧ (∀ n : ℤ, realWeight 1 ≠ n) ∧ ∀ n : ℤ, realWeight 2 ≠ n := by
  refine ⟨irrational_sqrt_two, fun n h => ?_, fun n h => ?_⟩
  · simp only [realWeight] at h
    have h1 : (0 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  · simp only [realWeight] at h
    have h1 : (0 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (1 : ℤ) := by exact_mod_cast h2
    omega

/-- `[0, 1, 2]` is in nonincreasing order of `realWeight`. -/
theorem realWeight_sorted : ([0, 1, 2] : List (Fin 3)).Pairwise fun a b =>
    realWeight b ≤ realWeight a := by
  have := one_lt_sqrt_two
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, realWeight]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num⟩

/-- The weights are nonnegative. -/
theorem realWeight_nonneg : ∀ x ∈ uniformTwoThree.E,
    0 ≤ realWeight x := by
  have := one_lt_sqrt_two
  intro x _
  match x with
  | 0 => simp only [realWeight]; linarith
  | 1 => simp only [realWeight]; norm_num
  | 2 => simp only [realWeight]; norm_num

/-- The listing covers the ground set. -/
theorem realWeight_ground : ∀ x, x ∈ uniformTwoThree.E ↔
    x ∈ ([0, 1, 2] : List (Fin 3)) := fun x =>
  ⟨fun _ => (by decide : ∀ y : Fin 3, y ∈ ([0, 1, 2] : List (Fin 3))) x, fun _ => Set.mem_univ x⟩

/-- The scan keeps `0` and `1`. -/
theorem realWeight_greedy_ret : (matroidGreedy atMostTwo [0, 1, 2]).ret = {0, 1} := by decide

/-- **Nonintegral greedy optimum.** The greedy result is a base, and every independent set of the
uniform matroid weighs at most `√2 + 1/2` under `realWeight`. -/
theorem realWeight_optimal :
    uniformTwoThree.IsBase ↑(matroidGreedy atMostTwo [0, 1, 2]).ret ∧
      ∀ I : Finset (Fin 3), uniformTwoThree.Indep ↑I →
        ∑ x ∈ I, realWeight x ≤ √2 + 1 / 2 := by
  obtain ⟨hbase, hopt⟩ := matroidGreedy_real_optimal atMostTwo_iff realWeight realWeight_nonneg
    realWeight_ground realWeight_sorted
  refine ⟨hbase, fun I hI => ?_⟩
  have h := hopt I hI
  rw [realWeight_greedy_ret] at h
  simpa [realWeight] using h

/-- The competitor `{1, 2}` weighs `5/6`, below the greedy value. -/
example : ∑ x ∈ ({1, 2} : Finset (Fin 3)), realWeight x ≤ √2 + 1 / 2 :=
  realWeight_optimal.2 {1, 2} ((atMostTwo_iff _).1 (by decide))

/-! ## The nonnegativity hypothesis -/

/-- The oracle accepting every subset of `Unit`. -/
def acceptAll (_ : Finset Unit) : Bool := true

/-- `acceptAll` decides independence in the free matroid on `Unit`. -/
theorem acceptAll_iff : ∀ S, acceptAll S = true ↔
    (Matroid.freeOn (Set.univ : Set Unit)).Indep ↑S := fun S => by
  simp [acceptAll, Matroid.freeOn_indep_iff]

/-- With the weight `-1/2`, greedy returns `{()}` and the empty independent set weighs more. -/
theorem negHalf_not_optimal :
    (matroidGreedy acceptAll [()]).ret = {()} ∧
      ¬ ∀ I : Finset Unit, (Matroid.freeOn (Set.univ : Set Unit)).Indep ↑I →
        ∑ _x ∈ I, (-1 / 2 : ℝ) ≤ ∑ _x ∈ (matroidGreedy acceptAll [()]).ret, (-1 / 2 : ℝ) := by
  have hret : (matroidGreedy acceptAll [()]).ret = {()} := by decide
  refine ⟨hret, fun h => ?_⟩
  have h0 := h ∅ ((acceptAll_iff ∅).1 rfl)
  rw [hret] at h0
  norm_num at h0

#print axioms matroidGreedy_real_optimal
#print axioms matroidGreedy_optimal_of_nonneg
#print axioms realWeight_optimal
#print axioms realWeight_nonintegral
#print axioms negHalf_not_optimal

end CSLibExtTest.Algorithms.Lean.Greedy.MatroidGreedyNonnegTests
