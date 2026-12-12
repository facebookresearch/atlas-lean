/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PositiveOperatorKernel
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith

/-!
# Small-time stochastic continuity on compact state spaces

On a compact metric Borel space, strong convergence of positive unital operators
to the identity controls the probability that their representing Markov kernels
move far from their starting points, uniformly in the starting state. The proof
uses a finite cover and scaled distance observables.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal
open MathlibExt.Probability.PositiveOperatorKernel

namespace MathlibExt.Probability.CompactFellerStochasticContinuity

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Uniform small-time kernel tails on a compact state space.** Let `T t` be a family of
positive unital operators on `C(E, ℝ)` that converges strongly to the identity as `t → 0`.
For each `ε > 0` and `η > 0`, the representing kernels have mass at most `η` outside the
open `ε`-ball around their starting state for all sufficiently small times, uniformly in
that state. The limit uses the full neighborhood filter at zero, so it also forces
`T 0 f = f` for every `f`. No semigroup law is needed for this bound. -/
public theorem uniform_small_time_tail
    (T : ℝ≥0 → (C(E, ℝ) →P[ℝ] C(E, ℝ)))
    (hunit : ∀ t, T t 1 = 1)
    (hstrong : ∀ f : C(E, ℝ), Tendsto (fun t => T t f) (𝓝 0) (𝓝 f))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ≥0, (t : ℝ) < δ → ∀ x : E,
      (markovKernelOfPositiveOperator (T t) (hunit t) x) {y | ε ≤ dist x y} ≤
        ENNReal.ofReal η
    := by
  classical
  have hε2 : 0 < ε / 2 := half_pos hε
  have hη2 : 0 < η / 2 := half_pos hη
  let f (a : E) : C(E, ℝ) := ⟨fun y => dist a y / (ε / 2), by fun_prop⟩
  let U (a : E) : Set E := {x | dist a x < ε / 2 ∧ f a x < η / 2}
  have hU (a : E) : U a ∈ 𝓝 a := by
    change {x | dist a x < ε / 2} ∩ {x | f a x < η / 2} ∈ 𝓝 a
    apply Filter.inter_mem
    · exact (continuous_const.dist continuous_id).continuousAt.eventually_lt_const
        (by simpa using hε2)
    · exact (f a).continuous.continuousAt.eventually_lt_const (by simpa [f] using hη2)
  obtain ⟨s, hs⟩ := finite_cover_nhds hU
  have htime : ∀ᶠ t in 𝓝 (0 : ℝ≥0), ∀ a ∈ s, dist (T t (f a)) (f a) < η / 2 := by
    apply (Filter.eventually_all_finset s).mpr
    intro a ha
    exact (Metric.tendsto_nhds.mp (hstrong (f a))) _ hη2
  obtain ⟨δ, hδ, htimeδ⟩ := Metric.eventually_nhds_iff.mp htime
  refine ⟨δ, hδ, fun t ht x => ?_⟩
  have ht' : dist t 0 < δ := by simpa [NNReal.dist_eq] using ht
  obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp (hs.symm ▸ Set.mem_univ x)
  have hx₁ : dist a x < ε / 2 := hx.1
  have hx₂ : f a x < η / 2 := hx.2
  have hclose := htimeδ ht' a ha
  have hpoint := ContinuousMap.dist_apply_le_dist (f := T t (f a)) (g := f a) x
  have hint : T t (f a) x ≤ η := by
    rw [Real.dist_eq] at hpoint
    have := (le_abs_self (T t (f a) x - f a x)).trans hpoint
    linarith
  have hfi : Integrable (f a)
      (markovKernelOfPositiveOperator (T t) (hunit t) x) :=
    (f a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    (markovKernelOfPositiveOperator (T t) (hunit t) x) {y | ε ≤ dist x y} ≤
        ENNReal.ofReal (∫ y, f a y ∂markovKernelOfPositiveOperator (T t) (hunit t) x) := by
      apply hfi.measure_le_integral
      · exact Filter.Eventually.of_forall fun y => div_nonneg dist_nonneg hε2.le
      · intro y hy
        change 1 ≤ dist a y / (ε / 2)
        apply (le_div_iff₀ hε2).mpr
        have htri := dist_triangle x a y
        rw [dist_comm x a] at htri
        change ε ≤ dist x y at hy
        linarith
    _ ≤ ENNReal.ofReal η := by
      rw [integral_markovKernelOfPositiveOperator]
      exact ENNReal.ofReal_le_ofReal hint

end MathlibExt.Probability.CompactFellerStochasticContinuity
