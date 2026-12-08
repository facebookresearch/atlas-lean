/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Tests for community recovery from local pairwise measurements
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.CommunityRecoveryLocality

open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open MathlibExt.InformationTheory MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The per-vertex error rate `1/4` as a point of `[0, 1]`. -/
noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- `√(1/4 · (1 - 1/4)) = √3 / 4`. -/
theorem sqrt_three_sixteenths : √((1 / 4 : ℝ) * (1 - 1 / 4)) = √3 / 4 := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), div_mul_div_comm,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

/-! ### Labellings -/

/-- Flipping the labelling `1 0 0` gives `0 1 1`. -/
example : flipLabels (fun i : Fin 3 => decide (i = 0)) = fun i => decide (i ≠ 0) := by
  decide

/-- The all-`false` output recovers the all-`true` labelling up to a global flip. -/
example : RecoversUpToFlip (fun _ : Fin 2 => true) (fun _ => false) := by
  unfold RecoversUpToFlip flipLabels
  decide

/-- The all-`false` output does not recover the labelling `1 0`. -/
example : ¬ RecoversUpToFlip (fun i : Fin 2 => decide (i = 0)) (fun _ => false) := by
  unfold RecoversUpToFlip flipLabels
  decide

/-- The parity of the edge `s(0, 1)` under the labelling `1 0 0` is `1`, and of `s(1, 2)` is
`0`. -/
example : edgeParity (fun i : Fin 3 => decide (i = 0)) s(0, 1) = true ∧
    edgeParity (fun i : Fin 3 => decide (i = 0)) s(1, 2) = false := by
  simp [edgeParity]

/-! ### Measurement graphs -/

/-- In the ring `R_1` on five vertices, `0` and `4` are adjacent (cyclic distance `1`) while
`0` and `2` are not. -/
example : (ringGraph 5 1).Adj 0 4 ∧ ¬ (ringGraph 5 1).Adj 0 2 := by
  decide

/-- The ring `R_1` on five vertices is a cycle with five edges. -/
theorem ringGraph_five_one_card : (ringGraph 5 1).edgeFinset.card = 5 := by
  decide

/-- In the line `L_1` on five vertices, `3` and `4` are adjacent while `0` and `4` are not, and
the line has four edges. -/
example : (lineGraph 5 1).Adj 3 4 ∧ ¬ (lineGraph 5 1).Adj 0 4 ∧
    (lineGraph 5 1).edgeFinset.card = 4 := by
  decide

/-- In the `2 × 2` grid with radius `1`, the points `(0, 0)` and `(0, 1)` are adjacent and the
diagonal points `(0, 0)` and `(1, 1)` (distance `√2`) are not. -/
example : (gridGraph 2 1).Adj (0, 0) (0, 1) ∧ ¬ (gridGraph 2 1).Adj (0, 0) (1, 1) := by
  refine ⟨⟨by decide, by norm_num⟩, ?_⟩
  rintro ⟨-, h⟩
  norm_num at h

/-! ### Sampling model -/

/-- A noisy bit equals the true bit with probability `1 - q` and differs with probability `q`. -/
example (q : unitInterval) (b : Bool) :
    noisyBit q b b = ENNReal.ofReal (1 - q) ∧ noisyBit q b (!b) = ENNReal.ofReal q := by
  cases b <;> simp [noisyBit, flipMass]

/-- The bit-flip masses at `q = 1/4`. -/
example : flipMass quarter true = ENNReal.ofReal (1 / 4) ∧
    flipMass quarter false = ENNReal.ofReal (3 / 4) := by
  simp only [flipMass, quarter, ↓reduceIte, Bool.false_eq_true]
  norm_num

/-- A Poisson count is `0` with probability `exp (-λ)`. -/
example (lam : ℝ≥0) : poissonPMF lam 0 = ENNReal.ofReal (Real.exp (-lam)) := by
  rw [poissonPMF, Measure.toPMF_apply, poissonMeasure_singleton]
  simp

/-- Two independent draws give the list `[a, b]` with probability `μ a * μ b`, and a list of the
wrong length with probability `0`. -/
example (μ : PMF Bool) (a b : Bool) : iidList μ 2 [a, b] = μ a * μ b ∧ iidList μ 2 [a] = 0 := by
  simp [iidList_apply]

/-- No sample is taken on an edge with probability `exp (-λ)`. -/
example (lam : ℝ≥0) (μ : PMF Bool) :
    poissonSamples lam μ [] = ENNReal.ofReal (Real.exp (-lam)) := by
  simp [poissonSamples_apply]

/-- One sample equal to `true` is taken with probability `exp (-λ) λ μ(true)`. -/
example (lam : ℝ≥0) (μ : PMF Bool) :
    poissonSamples lam μ [true] = ENNReal.ofReal (Real.exp (-lam) * lam) * μ true := by
  simp [poissonSamples_apply]

/-- The pairwise samples of the ring `R_1` on three vertices form a probability measure, and the
likelihood of observing no sample at all is `exp (-λ) ^ 3`. -/
example (lam : ℝ≥0) (θ : unitInterval) (X : Fin 3 → Bool) :
    IsProbabilityMeasure (pairwiseLaw (ringGraph 3 1) lam θ X) ∧
      pairwiseLaw (ringGraph 3 1) lam θ X {fun _ => ⟨[]⟩} =
        ENNReal.ofReal (Real.exp (-lam)) ^ 3 := by
  refine ⟨inferInstance, ?_⟩
  rw [pairwiseLaw_singleton]
  simp only [poissonSamples_apply, List.length_nil, pow_zero, Nat.factorial_zero,
    Nat.cast_one, mul_one, div_one, List.map_nil, List.prod_nil, Finset.prod_const,
    Finset.card_univ]
  congr 1

/-- Flipping every label does not change the law of the pairwise samples, hence the error
probability of any estimator. -/
example (lam : ℝ≥0) (θ : unitInterval) (X : Fin 3 → Bool)
    (ψ : ((ringGraph 3 1).edgeSet → SampleList Bool) → Fin 3 → Bool) :
    errorProb (pairwiseLaw (ringGraph 3 1) lam θ) ψ (flipLabels X) =
      errorProb (pairwiseLaw (ringGraph 3 1) lam θ) ψ X :=
  errorProb_flipLabels (pairwiseLaw_flipLabels _ lam θ) ψ X

/-- The all-`false` guess recovers the all-`true` labelling (its flip) with probability one. -/
example (lam : ℝ≥0) (θ : unitInterval) :
    errorProb (pairwiseLaw (ringGraph 3 1) lam θ) (fun _ _ => false) (fun _ => true) = 0 := by
  have h : RecoversUpToFlip (fun _ : Fin 3 => true) (fun _ => false) :=
    Or.inr (by funext i; simp [flipLabels])
  simp [errorProb, h]

/-- The all-`false` guess on the labelling `1 0 0` errs with probability one. -/
example (lam : ℝ≥0) (θ : unitInterval) :
    errorProb (pairwiseLaw (ringGraph 3 1) lam θ) (fun _ _ => false)
      (fun i => decide (i = 0)) = 1 := by
  have h : ¬ RecoversUpToFlip (fun i : Fin 3 => decide (i = 0)) (fun _ => false) := by
    unfold RecoversUpToFlip flipLabels
    decide
  simp [errorProb, h]

/-- A constant guess has worst-case error probability `1` on the ring `R_1` with three vertices,
and every error probability lies in `[0, 1]`. -/
example (lam : ℝ≥0) (θ : unitInterval)
    (ψ : ((ringGraph 3 1).edgeSet → SampleList Bool) → Fin 3 → Bool) (X : Fin 3 → Bool) :
    worstCaseError (pairwiseLaw (ringGraph 3 1) lam θ) (fun _ _ => false) = 1 ∧
      errorProb (pairwiseLaw (ringGraph 3 1) lam θ) ψ X ∈ Set.Icc 0 1 ∧
      worstCaseError (pairwiseLaw (ringGraph 3 1) lam θ) ψ ∈ Set.Icc 0 1 :=
  ⟨worstCaseError_const (i := 0) (j := 1) (by decide) _, errorProb_mem_Icc ψ X,
    worstCaseError_mem_Icc ψ⟩

/-- The expected sample size of the ring `R_1` on five vertices at rate `2` is `10`. -/
example : sampleSize (ringGraph 5 1) 2 = 10 := by
  rw [sampleSize, ringGraph_five_one_card]
  norm_num

/-! ### Thresholds -/

/-- The ring threshold vanishes for one vertex (`log 1 = 0`). -/
example (θ : ℝ) : ringThreshold 1 θ = 0 := by
  simp [ringThreshold]

/-- At `θ = 1/4`, `m* = n log n / (2 - √3)`. -/
example (n : ℕ) : ringThreshold n (1 / 4) = n * Real.log n / (2 - √3) := by
  rw [ringThreshold_eq n (by norm_num) (by norm_num), sqrt_three_sixteenths]
  ring_nf

/-- The ring threshold is positive for two vertices at `θ = 1/4`. -/
example : 0 < ringThreshold 2 (1 / 4) :=
  ringThreshold_pos le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- For a line with `β = 3/4` the factor `max (1/2) β` is `3/4`. -/
example (n : ℕ) (θ : ℝ) : lineThreshold n (3 / 4) θ =
    3 / 4 * n * Real.log n / (1 - Real.exp (-bernoulliKL (1 / 2) θ)) := by
  rw [lineThreshold, max_eq_right (by norm_num)]

/-- For a line with `β = 1/4` the factor `max (1/2) β` is `1/2`. -/
example (n : ℕ) (θ : ℝ) : lineThreshold n (1 / 4) θ =
    1 / 2 * n * Real.log n / (1 - Real.exp (-bernoulliKL (1 / 2) θ)) := by
  rw [lineThreshold, max_eq_left (by norm_num)]

/-- For a grid with `β = 1/16` the factor `max (1/2) (4 β)` is `1/2`, and with `β = 1/4` it is
`1`. -/
example (n : ℕ) (θ : ℝ) :
    gridThreshold n (1 / 16) θ =
        1 / 2 * n * Real.log n / (1 - Real.exp (-bernoulliKL (1 / 2) θ)) ∧
      gridThreshold n (1 / 4) θ =
        1 * n * Real.log n / (1 - Real.exp (-bernoulliKL (1 / 2) θ)) := by
  constructor
  · rw [gridThreshold, max_eq_left (by norm_num)]
  · rw [gridThreshold, max_eq_right (by norm_num)]
    norm_num

/-! ### `L`-wise samples -/

/-- `C(2, 1) (1/2) (1/2) = 1/2`. -/
example : binomialMass 2 (1 / 2) 1 = 1 / 2 := by
  norm_num [binomialMass]

/-- For `L = 3` and `p = 1/4`: `P₀(0) = 7/16`, `P₁(0) = 3/16` and `P₀(2) = P₁(0)`. -/
example : lwiseP0 3 (1 / 4) 0 = 7 / 16 ∧ lwiseP1 3 (1 / 4) 0 = 3 / 16 ∧
    lwiseP0 3 (1 / 4) 2 = 3 / 16 := by
  norm_num [lwiseP0, lwiseP1, binomialMass]

/-- Reversal exchanges `P₀` and `P₁`. -/
example (p : ℝ) : lwiseP0 4 p (Fin.rev 1) = lwiseP1 4 p 1 ∧
    lwiseP1 4 p (Fin.rev 1) = lwiseP0 4 p 1 :=
  ⟨lwiseP0_rev p 1, lwiseP1_rev p 1⟩

/-- For `L = 2` and `p = 1/4`, `D(P₀, P₁) = KL(1/2 ‖ 3/8)` and the `L`-wise threshold is the ring
threshold at `θ = 3/8`. -/
example (n : ℕ) : chernoffInformation (lwiseP0 2 (1 / 4)) (lwiseP1 2 (1 / 4)) =
      bernoulliKL (1 / 2) (3 / 8) ∧ lwiseThreshold n 2 (1 / 4) = ringThreshold n (3 / 8) := by
  constructor
  · rw [chernoffInformation_lwiseP0_lwiseP1_two (by norm_num) (by norm_num)]
    norm_num
  · rw [lwiseThreshold_two n (by norm_num) (by norm_num)]
    norm_num

/-- For `L = 1` the closed form has the single term `√(1 · 1) = 1`, so `D(P₀, P₁) = 0`. -/
example : chernoffInformation (lwiseP0 1 (1 / 4)) (lwiseP1 1 (1 / 4)) = 0 := by
  rw [chernoffInformation_lwiseP0_lwiseP1 le_rfl (by norm_num) (by norm_num)]
  norm_num

/-- An `L`-wise sample on two vertices reads `x` itself with probability
`((1 - p)² + p²) / 2` and reads the flipped pair with the same probability. -/
example (p : unitInterval) (x : Fin 2 → Bool) :
    lwiseSample p x x = 2⁻¹ * ENNReal.ofReal (1 - p) ^ 2 + 2⁻¹ * ENNReal.ofReal p ^ 2 ∧
      lwiseSample p x (flipLabels x) = lwiseSample p x x := by
  constructor
  · simp [lwiseSample, flipMass, Fin.prod_univ_two, sq]
  · simp [lwiseSample, flipMass, flipLabels, Fin.prod_univ_two, add_comm]

/-- A global flip of the labels does not change the law of an `L`-wise sample. -/
example (p : unitInterval) :
    lwiseSample p ![true, false] = lwiseSample p ![false, true] := by
  have h : ![false, true] = flipLabels ![true, false] := by
    funext i
    fin_cases i <;> rfl
  rw [h, lwiseSample_flipLabels]

/-- The `2`-cliques of the ring `R_1` on four vertices are its four edges, `R_1` on five vertices
has no triangle, and `R_2` on five vertices (the complete graph) has ten. -/
example : (ringCliques 4 1 2).card = 4 ∧ (ringCliques 5 1 3).card = 0 ∧
    (ringCliques 5 2 3).card = 10 := by
  decide

/-- The expected sample size on the four `2`-cliques of `R_1` at rate `3` is `12`. -/
example : lwiseSampleSize (ringCliques 4 1 2) 3 = 12 := by
  have h : (ringCliques 4 1 2).card = 4 := by decide
  rw [lwiseSampleSize, h]
  norm_num

/-- The `L`-wise samples form a probability measure that does not see a global flip, and a
constant guess has worst-case error probability `1`. -/
example (lam : ℝ≥0) (p : unitInterval) (X : Fin 4 → Bool) :
    IsProbabilityMeasure (lwiseLaw (ringCliques 4 1 2) lam p X) ∧
      lwiseLaw (ringCliques 4 1 2) lam p (flipLabels X) = lwiseLaw (ringCliques 4 1 2) lam p X ∧
      worstCaseError (lwiseLaw (ringCliques 4 1 2) lam p) (fun _ _ => true) = 1 :=
  ⟨inferInstance, lwiseLaw_flipLabels _ lam p X,
    worstCaseError_const (i := 0) (j := 1) (by decide) _⟩

end DomainsTest.Biology.ComputationalBiology.CommunityRecoveryLocality

end
