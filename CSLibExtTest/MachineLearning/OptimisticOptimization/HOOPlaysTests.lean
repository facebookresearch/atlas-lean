/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.HOOPlays
public import CSLibExtTest.MachineLearning.OptimisticOptimization.ShrinkingRegionsTests

/-!
# Tests for the plays below a suboptimal node by HOO

HOO on the closed dyadic tree of coverings of `[0, 1]`, which shrinks geometrically for `|x - y|`
with `ν₁ = 2`, `ρ = 1/2` and `ν₂ = 1/2`, with the noisy evaluations whose reward at the arm `x` is
`x`, the tie-breaking rules that choose the child `0` in every round, and the left endpoint
`i / 2^h` of each region `(h, i)` as its point. The mean-payoff function `f(x) = x` is weakly
Lipschitz for `|x - y|`, and `f* = 1`. The node `(2, 0)`, of region `[0, 1/4]`, has suboptimality
`3/4 > 2 (1/2)^2 = 1/2`, so all the hypotheses hold, and HOO plays below it at most
`8 log n / (1/4)² + 4 = 128 log n + 4` times in expectation in the first `n ≥ 1` rounds. The noisy
evaluations, the point kernels, the node `(2, 0)` and the facts about them are public, for the tests
of HOO with random tie-breaking.

For any strategy and any noisy evaluations, with every round selected, the concentration bound
reads `ℙ(∑_{s < n} (Y_{s+1} - f(X_{s+1})) ≥ a) ≤ exp(-2a² / n)` for `n ≥ 1` and `a ≥ 0`, and
likewise for the lower tail.

The selections `firstPlays` and `laterPlays` at their cutoff: at the root, with `u = 1`, the empty
history is among the first plays and not among the later ones, as no earlier round has played below
the root; after one round the answers reverse, as that round played below the root.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization

open Set MeasureTheory ProbabilityTheory unitInterval Cslib.MachineLearning.OptimisticOptimization
  Cslib.MachineLearning.OptimisticOptimization.HOO

/-! ## Concentration with every round selected -/

/-- The upper tail with every round selected. -/
example {X : Type*} [MeasurableSpace X] (ν : NoisyEvaluations X) (π : Strategy X) {n : ℕ}
    (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) :
    interaction ν π n {η | a ≤ ∑ s : Fin n, (((η s).2 : ℝ) - meanPayoff ν (η s).1)} ≤
      ENNReal.ofReal (Real.exp (-(2 * a ^ 2 / n))) := by
  have := interaction_le_selectedSum_le (ν := ν) π (S := fun _ ↦ univ)
    (fun _ ↦ MeasurableSet.univ) (n := n) (u := n) (by exact_mod_cast hn)
    (fun η ↦ by simp [selectedCount]) ha
  simpa [selectedSum] using this

/-- The lower tail with every round selected. -/
example {X : Type*} [MeasurableSpace X] (ν : NoisyEvaluations X) (π : Strategy X) {n : ℕ}
    (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) :
    interaction ν π n {η | ∑ s : Fin n, (((η s).2 : ℝ) - meanPayoff ν (η s).1) ≤ -a} ≤
      ENNReal.ofReal (Real.exp (-(2 * a ^ 2 / n))) := by
  have := interaction_selectedSum_le_neg_le (ν := ν) π (S := fun _ ↦ univ)
    (fun _ ↦ MeasurableSet.univ) (n := n) (u := n) (by exact_mod_cast hn)
    (fun η ↦ by simp [selectedCount]) ha
  simpa [selectedSum] using this

/-! ## The selections at their cutoff -/

/-- At the root, with `u = 1`, the empty history is among the first plays, not the later ones. -/
example {X : Type*} [MeasurableSpace X] (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (η : History X 0) :
    η ∈ firstPlays ν₁ ρ τ Node.root 1 0 ∧ η ∉ laterPlays ν₁ ρ τ Node.root 1 0 := by
  simp [firstPlays, laterPlays, count, isDesc_root]

/-- After one round, which played below the root, the answers reverse. -/
example {X : Type*} [MeasurableSpace X] (ν₁ ρ : ℝ) (τ : ℕ → Node 2 → Fin 2) (η : History X 1) :
    η ∉ firstPlays ν₁ ρ τ Node.root 1 1 ∧ η ∈ laterPlays ν₁ ρ τ Node.root 1 1 := by
  simp [firstPlays, laterPlays, count, isDesc_root]

/-! ## HOO on the closed dyadic tree of `[0, 1]` -/

/-- The noisy evaluations whose reward at the arm `x` of `[0, 1]` is `x`. -/
public noncomputable def identityEvals : NoisyEvaluations (Icc (0 : ℝ) 1) where
  kernel := Kernel.deterministic (fun x ↦ (x : I)) measurable_id
  isMarkovKernel_kernel := inferInstance

public theorem meanPayoff_identityEvals (x : Icc (0 : ℝ) 1) :
    meanPayoff identityEvals x = x := by
  simp [meanPayoff, identityEvals, Kernel.deterministic_apply]

public theorem identityEvals_isWeaklyLipschitz : IsWeaklyLipschitz identityEvals closedAbsDist :=
  IsWeaklyLipschitz.of_abs_sub_le fun x y ↦ by
    rw [meanPayoff_identityEvals, meanPayoff_identityEvals, closedAbsDist_apply]

public theorem bestMeanPayoff_identityEvals : bestMeanPayoff identityEvals = 1 :=
  le_antisymm (ciSup_le fun x ↦ meanPayoff_le_one _ x)
    (by simpa [meanPayoff_identityEvals] using
      meanPayoff_le_bestMeanPayoff identityEvals (⟨1, by norm_num, le_rfl⟩ : Icc (0 : ℝ) 1))

/-- The supremum of `f(x) = x` on the region `(2, 0) = [0, 1/4]` is `1/4`. -/
public theorem iSup_region_two_zero :
    ⨆ x : closedDyadicTree.region 2 0, meanPayoff identityEvals x = 1 / 4 := by
  have hne := (closedDyadicTree_shrinksGeometrically.region_nonempty 2 0).to_subtype
  let p : Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  have hp : p ∈ closedDyadicTree.region 2 0 := by
    rw [mem_closedDyadicTree_region]
    norm_num [p]
  refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
  · have hx := (mem_closedDyadicTree_region.1 x.2).2
    rw [meanPayoff_identityEvals]
    norm_num at hx
    linarith
  · have hbdd : BddAbove (range fun x : closedDyadicTree.region 2 0 ↦
        meanPayoff identityEvals x) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; exact meanPayoff_le_one _ (x : Icc (0 : ℝ) 1)⟩
    simpa [meanPayoff_identityEvals, p] using le_ciSup hbdd ⟨p, hp⟩

/-- The left endpoint `i / 2^h` of the region `(h, i)`. -/
public noncomputable def leftPoint (a : Node 2) : Icc (0 : ℝ) 1 :=
  ⟨(a.2 : ℝ) / 2 ^ a.1, by positivity, by
    rw [div_le_one (by positivity)]
    exact_mod_cast a.2.isLt.le⟩

public theorem leftPoint_mem (a : Node 2) : leftPoint a ∈ closedDyadicTree.region a.1 a.2 := by
  rw [mem_closedDyadicTree_region]
  simp only [leftPoint]
  constructor <;> field_simp <;> linarith

/-- The point kernels that play the left endpoint of each region. -/
public noncomputable def leftKernels : PointKernels closedDyadicTree :=
  PointKernels.ofPoints leftPoint leftPoint_mem

/-- The rules that always choose the child `0`. -/
def chooseZero : ℕ → Node 2 → Fin 2 := fun _ _ ↦ 0

/-- The node `(2, 0)`, of region `[0, 1/4]`. -/
@[expose] public def nodeTwoZero : Node 2 := ⟨2, 0⟩

/-- All the hypotheses hold for the node `(2, 0)`: HOO plays below it at most `128 log n + 4`
times in expectation in the first `n ≥ 1` rounds. -/
example (n : ℕ) (hn : 1 ≤ n) :
    ∫ η, (count (nodes 2 (1 / 2) chooseZero (rewards η)) nodeTwoZero : ℝ)
      ∂interaction identityEvals (hooStrategy closedDyadicTree 2 (1 / 2) chooseZero leftKernels) n ≤
      128 * Real.log n + 4 := by
  have hrho : (2 : ℝ) * (1 / 2) ^ ((nodeTwoZero.1 : ℕ) : ℝ) = 1 / 2 := by
    rw [Real.rpow_natCast]
    norm_num [nodeTwoZero]
  have hsup : ⨆ x : closedDyadicTree.region nodeTwoZero.1 nodeTwoZero.2,
      meanPayoff identityEvals x = 1 / 4 := iSup_region_two_zero
  have h := integral_count_le closedDyadicTree_shrinksGeometrically
    identityEvals_isWeaklyLipschitz chooseZero leftKernels
    (hooStrategy_kernel_apply closedDyadicTree 2 (1 / 2) chooseZero leftKernels)
    (a := nodeTwoZero) (by rw [hrho, hsup, bestMeanPayoff_identityEvals]; norm_num) hn
  rw [hrho, hsup, bestMeanPayoff_identityEvals] at h
  convert h using 2
  norm_num
  ring

end CSLibExtTest.MachineLearning.OptimisticOptimization
