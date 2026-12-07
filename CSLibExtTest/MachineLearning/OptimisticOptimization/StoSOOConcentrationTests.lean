/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.UnitInterval
import CSLibExt.MachineLearning.OptimisticOptimization.StoSOOConcentration

/-!
# Tests for the concentration of the estimates of StoSOO

* Before any evaluation, the b-value of every node on the stacks is `+∞`; with the budget
  `n = 0`, no point is evaluated.
* Constant rewards read constant stacks, and the rewards read from given stacks read them.
* Constant stacks on a one-point probability space satisfy the hypotheses of the concentration
  of the estimates of StoSOO, which then applies to them, and its event is measurable.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOOConcentration

open Finset unitInterval MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.StoSOO

variable {X : Type*} {K : ℕ} (P : HierarchicalPartition X K)

/-- Before any evaluation, the b-value of every node on the stacks is `+∞`. -/
example (k n : ℕ) (δ : ℝ) (z : X → ℕ → I) (a : Node K) : stackBValue P k n δ z [] a = ⊤ := by
  simp [stackBValue, count_nil]

/-- With the budget `n = 0`, no point is evaluated. -/
example (k H : ℕ) (δ : ℝ) (τ : TieRule K) (z : X → ℕ → I) (x : X) :
    ¬EvaluatedBy P k H 0 δ τ z x := by
  rintro ⟨j, hlen, a, ha, -⟩
  rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)] at ha
  exact List.not_mem_nil ha

/-- Constant rewards read constant stacks. -/
example (k H n : ℕ) (δ : ℝ) (τ : TieRule K) (c : I) :
    ReadsStacks P k H n δ τ (fun _ _ ↦ c) fun _ ↦ c :=
  fun _ _ _ _ ↦ rfl

/-- The rewards read from given stacks read them. -/
example (k H n : ℕ) (δ : ℝ) (τ : TieRule K) (z : X → ℕ → I) :
    ReadsStacks P k H n δ τ z (stackRewards P k H n δ τ z) :=
  readsStacks_stackRewards P k H n δ τ z

public section

/-- Constant random variables with values in `[0, 1]` on the one-point probability space, the
Dirac measure on `Unit`, are independent. Mathlib has the independence of a constant from any
random variable (`ProbabilityTheory.indepFun_const_left`), but not of a whole family. It is public
so that other test modules can use it for constant reward stacks. -/
theorem iIndepFun_const_unit {ι : Type*} (c : ι → I) :
    iIndepFun (fun i (_ : Unit) ↦ c i) (Measure.dirac ()) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  have hm : ∀ s : Set Unit, Measure.dirac () s = if () ∈ s then 1 else 0 := fun s ↦ by
    rw [Measure.dirac_apply' _ (Set.toFinite s).measurableSet]
    simp [Set.indicator]
  simp only [hm, Set.mem_iInter, Set.mem_preimage]
  rw [Finset.prod_boole]

end

/-- Constant stacks on the one-point probability space satisfy the hypotheses of the
concentration of the estimates of StoSOO, with constant rewards, which then applies. -/
example (k H n : ℕ) (δ : ℝ) (hδ : 0 < δ) (τ : TieRule K) (c : I) :
    1 - 2 * δ ≤ (Measure.dirac ()).real {_ω : Unit | ∀ j,
      (state P k H τ (bValue P k n δ fun _ ↦ c) j).evals.length ≤ n →
        Accurate P k n δ (fun _ ↦ (c : ℝ)) (fun _ ↦ c)
          (state P k H τ (bValue P k n δ fun _ ↦ c) j).evals} :=
  measureReal_accurate_ge (μ := Measure.dirac ()) P τ (Z := fun _ _ _ ↦ c)
    (fun _ _ _ _ ↦ measurable_const) (iIndepFun_const_unit _) (fun _ _ _ _ ↦ by simp) hδ
    (y := fun _ _ ↦ c) fun _ ↦ fun _ _ _ _ ↦ rfl

/-- The event of the concentration is measurable, here for constant stacks and rewards. -/
example (k H n : ℕ) (δ : ℝ) (τ : TieRule K) (c : I) :
    MeasurableSet {_ω : Unit | ∀ j,
      (state P k H τ (bValue P k n δ fun _ ↦ c) j).evals.length ≤ n →
        Accurate P k n δ (fun _ ↦ (c : ℝ)) (fun _ ↦ c)
          (state P k H τ (bValue P k n δ fun _ ↦ c) j).evals} :=
  measurableSet_accurate P τ (Z := fun _ _ _ ↦ c) (fun _ _ _ _ ↦ measurable_const)
    (y := fun _ _ ↦ c) fun _ ↦ fun _ _ _ _ ↦ rfl

end CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOOConcentration
