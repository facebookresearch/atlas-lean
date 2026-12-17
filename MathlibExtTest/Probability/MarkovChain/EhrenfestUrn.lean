/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.EhrenfestUrn
import MathlibExt.Probability.FiniteMarkovChain

open ProbabilityTheory SimpleGraph Finset
open ProbabilityTheory.EhrenfestUrn
open MathlibExt.Probability.IndianBuffet (onesCount)

-- At either endpoint the next count is deterministic; the urn is not lazy.
example : (transition (n := 4) (by decide)).prob 0 1 = 1 ∧
    (transition (n := 4) (by decide)).prob 4 3 = 1 := by
  norm_num [transition_apply]

-- For four balls the binomial mass at the center is 6/16.
example : (binomialLaw 4).val 2 = 3 / 8 ∧
    (transition (by decide)).IsStationary (binomialLaw 4) := by
  refine ⟨?_, (binomial_stationary _).2⟩
  norm_num [binomialLaw, binomProbHalf, Nat.choose]

-- Two of the three coordinate flips raise the weight of (1,0,0) to two.
open scoped Classical in
example : let x : Fin 3 → Bool := ![true, false, false]
    (∑ y with onesCount y = 2, (hypercubeGraph 3).simpleWalkMatrix x y) = 2 / 3 := by
  intro x
  have h := hypercube_weight_transition (n := 3) (by decide) x 1 2
    (by exact (show onesCount ![true, false, false] = 1 by decide))
  simpa [transition_apply] using h

-- In an infinite sequence of urn draws initialized in equilibrium, every time marginal agrees.
open MeasureTheory MathlibExt.Probability.FiniteMarkovChain in
example {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {X : ℕ → Ω → Fin (n + 1)} {F : Filtration ℕ m}
    (hX : IsFiniteMarkovChain X (transition hn) F μ)
    (h₀ : ∀ j, μ.map (X 0) {j} = ENNReal.ofReal ((binomialLaw n).val j)) (t : ℕ) :
    ∀ j, μ.map (X t) {j} = ENNReal.ofReal ((binomialLaw n).val j) := by
  induction t with
  | zero => exact h₀
  | succ t ih =>
    intro j
    let P := transition hn
    have hstep (k) : finiteChainKernel P k {j} = ENNReal.ofReal (P.prob k j) := by
      simpa only [coe_singleton, sum_singleton] using finiteChainKernel_apply P k {j}
    rw [hX.map_succ_eq_bind t, Measure.bind_apply (measurableSet_singleton j)
      (finiteChainKernel P).measurable.aemeasurable, lintegral_fintype]
    simp_rw [hstep, ih, ← ENNReal.ofReal_mul (P.nonneg _ _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      mul_nonneg (P.nonneg _ _) ((binomialLaw n).nonneg i))]
    congr 1
    simpa only [mul_comm] using (binomial_stationary hn).2 j
