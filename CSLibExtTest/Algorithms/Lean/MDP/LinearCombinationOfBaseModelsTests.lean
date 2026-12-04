/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearCombinationOfBaseModels
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Probability.Kernel.Basic
import Mathlib.Tactic.FinCases
import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Tests for linear combinations of base models

* The parameter `W = (1, 0)ᵀ` with `d = 1` and `φ ≡ 1` picks the first base law.
* The matrix `W` with columns `(1/2, 1/2)` and `(1, 0)` maps the feature `(1/2, 1/2)` to the
  weights `(3/4, 1/4)`, a point of the simplex (`exists_weights_eq_mulVec`).
* A true model equal to a base model has approximation error `0`
  (`combinationError_eq_zero_iff`), and one base model on two states whose transitions are a
  Dirac mass at `false`, against a true model whose transitions are a Dirac mass at `true`, has
  approximation error `2`, the total variation norm of two distinct Dirac masses
  (`exists_isMinOn_combinationObjective`).
* Constant Markov kernels with a constant feature combine into a Markov kernel
  (`exists_isMarkovKernel_combinedLaw`).
* For the partition of `Bool × Unit` by the state, the weights on each cell are the matching column
  of `W` (`partition_feature`), and the equal-weight global combination of two base models is a
  model `M(W)` (`image_combinedLaw_single`).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.LinearCombinationOfBaseModelsTest

open Cslib.Algorithms.Lean.MarkovDecision MeasureTheory ProbabilityTheory Convexity Matrix
open scoped ENNReal

/-! ### Weights -/

/-- The constant feature map `φ ≡ 1` of `d = 1`. -/
noncomputable def one : Bool × Unit → StdSimplex ℝ (Fin 1) := fun _ => StdSimplex.single 0

/-- The parameter `(1, 0)ᵀ` picks the first base law. -/
example {Ω : Type*} [MeasurableSpace Ω] (ν : Fin 2 → Bool × Unit → Measure Ω) (x : Bool × Unit) :
    combinedLaw ν one (Matrix.of fun i _ => if i = 0 then 1 else 0) x = ν 0 x := by
  simp [combinedLaw, one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The columns `(1/2, 1/2)` and `(1, 0)`. -/
noncomputable def W₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1; 1 / 2, 0]

theorem W₂_mem : W₂ ∈ combinationParams 2 2 := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [W₂]
  · fin_cases j <;> norm_num [W₂, Fin.sum_univ_two]

/-- The feature `(1/2, 1/2)`. -/
noncomputable def half : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])

/-- `W₂` maps `(1/2, 1/2)` to the point `(3/4, 1/4)` of the simplex. -/
example : ∃ w : StdSimplex ℝ (Fin 2), w.weights 0 = 3 / 4 ∧ w.weights 1 = 1 / 4 := by
  obtain ⟨w, hw⟩ := exists_weights_eq_mulVec W₂_mem half
  refine ⟨w, ?_, ?_⟩
  · rw [hw]
    norm_num [W₂, half, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hw]
    norm_num [W₂, half, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Approximation error -/

/-- Base transitions: the first model goes to `false`, the second to `true`. -/
noncomputable def baseTrans : Fin 2 → Bool × Unit → Measure Bool :=
  fun k _ => Measure.dirac (decide (k = 1))

/-- Base rewards: a Dirac mass at `0` for both models. -/
noncomputable def baseReward : Fin 2 → Bool × Unit → Measure unitInterval :=
  fun _ _ => Measure.dirac 0

instance (k : Fin 2) (x : Bool × Unit) : IsProbabilityMeasure (baseTrans k x) := by
  unfold baseTrans; infer_instance

instance (k : Fin 2) (x : Bool × Unit) : IsProbabilityMeasure (baseReward k x) := by
  unfold baseReward; infer_instance

/-- A true model equal to the first base model is realizable: its approximation error is `0`. -/
example : combinationError (baseTrans 0) (baseReward 0) baseTrans baseReward one = 0 := by
  refine (combinationError_eq_zero_iff (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ _ => inferInstance) (fun _ _ => inferInstance)).1.2
    ⟨Matrix.of fun i _ => if i = 0 then 1 else 0, ⟨fun i j => ?_, fun j => ?_⟩, fun x => ?_⟩
  · fin_cases i <;> simp
  · simp
  · constructor <;>
      simp [combinedLaw, one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- With one base model going to `false` and a true model going to `true`, the approximation
error is `2`, the total variation norm of two distinct Dirac masses. -/
example : combinationError (fun _ => Measure.dirac true) (baseReward 0)
    (fun _ : Fin 1 => baseTrans 0) (fun _ : Fin 1 => baseReward 0) one = 2 := by
  obtain ⟨W, hW, -, hval⟩ := exists_isMinOn_combinationObjective (K := 1)
    (Pstar := fun _ => Measure.dirac true) (Rstar := baseReward 0) (P := fun _ => baseTrans 0)
    (R := fun _ => baseReward 0) (φ := one) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ _ => inferInstance) (fun _ _ => inferInstance)
  rw [← hval]
  have hW1 : W 0 0 = 1 := by simpa using hW.2 0
  have hlaw : ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Bool × Unit → Measure Ω) (x : Bool × Unit),
      combinedLaw (fun _ => ν) one W x = ν x := by
    intro Ω _ ν x
    simp [combinedLaw, one, Matrix.mulVec, dotProduct, hW1]
  have htv : tvDist (Measure.dirac true) (Measure.dirac false) = 2 := by
    rw [MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist,
      MathlibExt.Probability.TotalVariationDistance.totalVariationDist_dirac]
    norm_num
  simp only [combinationObjective, hlaw, baseTrans, baseReward, tvDist_self, add_zero]
  simp [htv]

/-! ### Kernels -/

/-- Constant Markov kernels with the constant feature `φ ≡ 1` combine into a Markov kernel. -/
example (W : Matrix (Fin 2) (Fin 1) ℝ) (hW : W ∈ combinationParams 2 1) :
    ∃ κ : Kernel (Bool × Unit) Bool, IsMarkovKernel κ ∧
      ∀ x, κ x = combinedLaw
        (fun k => ⇑(Kernel.const (Bool × Unit) (Measure.dirac (decide (k = 1))))) one W x :=
  exists_isMarkovKernel_combinedLaw (fun _ => measurable_const) hW

/-! ### Special cases -/

/-- The partition of `Bool × Unit` by the state. -/
def cell : Fin 2 → Set (Bool × Unit) := ![{x | x.1 = true}, {x | x.1 = false}]

/-- On the cell of `true` the weights are the first column of `W`. -/
example (φ : Bool × Unit → StdSimplex ℝ (Fin 2))
    (hφ : ∀ x i, (φ x).weights i = (cell i).indicator 1 x) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    W *ᵥ ⇑(φ (true, ())).weights = fun k => W k 0 := by
  have hdisj : Pairwise (Function.onFun Disjoint cell) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [cell, Function.onFun, Set.disjoint_left]
  have hcover : ⋃ i, cell i = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases h : x.1
    · exact ⟨1, by simp [cell, h]⟩
    · exact ⟨0, by simp [cell, h]⟩
  exact ((partition_feature (K := 2) cell hdisj hcover).2 φ hφ).1 W 0 (true, ()) (by simp [cell])

/-- The equal-weight global combination of the two base models is a model `M(W)`. -/
example : ((fun x => ∑ k, ENNReal.ofReal (half.weights k) • baseTrans k x),
      fun x => ∑ k, ENNReal.ofReal (half.weights k) • baseReward k x) ∈
    (fun W => (combinedLaw baseTrans one W, combinedLaw baseReward one W)) ''
      combinationParams 2 1 := by
  rw [show one = fun _ => StdSimplex.single 0 from rfl, image_combinedLaw_single]
  exact ⟨half, rfl⟩

end Cslib.Algorithms.Lean.MarkovDecision.LinearCombinationOfBaseModelsTest
