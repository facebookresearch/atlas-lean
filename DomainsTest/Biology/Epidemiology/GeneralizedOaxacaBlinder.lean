/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.GeneralizedOaxacaBlinder

/-!
# Tests for generalized Oaxaca–Blinder estimation
-/

open MathlibExt.Probability.Causality MathlibExt.Probability.Causality.GeneralizedOaxacaBlinder
open WantedExt.Biology.GeneralizedOaxacaBlinderWanted Finset Filter
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.GeneralizedOaxacaBlinder

private def outcomes : Fin 2 → Fin 4 → ℝ := ![![8, 12, 0, 2], ![2, 4, 9, 11]]

-- Neither fit interpolates the individual observations, but each arm total is correct.
example : predictionUnbiased outcomes (fun _ => (0 : Fin 0 → ℝ))
    (fun z _ => ![(1 : ℝ), 3] z) {0, 1} := by
  intro z
  have h : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  fin_cases z <;> norm_num [arm, outcomes, h, Fin.reduceFinMk]

-- With constant fitted arm means the observed contrast is 3 − 1, not the population ATE.
example : generalizedOaxacaBlinder outcomes (fun _ => (0 : Fin 0 → ℝ))
    (fun z _ => sampleMean (outcomes z) (arm {0, 1} z)) {0, 1} = 2 := by
  have h : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  have g := generalized_oaxaca_blinder (fun _ => 4) (fun _ => 2) 0 (fun _ _ => 0)
    (fun _ => outcomes) (fun _ _ _ _ => 0) (fun _ _ _ => 0) (fun _ => 1 / 2)
  rw [g.2.1 0 {0, 1} (by decide) (by decide)]
  norm_num [diffInMeans, sampleMean, h, outcomes, Fin.reduceFinMk]

-- An error process can be nonzero off the support of complete randomization.
example (N m : ℕ → ℕ) : vanishes N m (fun n S => if S.card = m n then 0 else 17) := by
  intro ε hε
  have hz (n) : randExp (m n) (fun S : Finset (Fin (N n)) =>
      if ε < |if S.card = m n then (0 : ℝ) else 17| then 1 else 0) = 0 := by
    rw [randExp, sum_eq_zero (fun S hS => ?_), zero_div]
    simp [mem_powersetCard_univ.mp hS, hε.not_gt]
  simpa only [hz] using (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (0 : ℝ)))

open MeasureTheory ProbabilityTheory

local instance assignmentSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := ⊤

-- Exact zero outcomes and fits give the degenerate Gaussian, without a positive-variance premise.
example (N m : ℕ → ℕ) (p : Fin 2 → ℝ) (hs : ∀ n, 0 < m n ∧ m n < N n)
    (hg : Tendsto N atTop atTop) (hp : ∀ z, 0 < p z ∧ p z < 1)
    (ha : ∀ z, Tendsto (fun n => allocation (N n) (m n) z) atTop (𝓝 (p z))) :
    letI : ∀ n, IsProbabilityMeasure (assignmentLaw (N n) (m n)) :=
      fun n => assignmentLaw_probability _ _ (hs n).2.le
    TendstoInDistribution (fun n (_ : Finset (Fin (N n))) => (0 : ℝ)) atTop id
      (fun n => assignmentLaw (N n) (m n)) (gaussianReal 0 0) := by
  have hz : vanishes N m (fun _ _ => 0) := by
    intro ε hε
    simp [randExp, hε.not_gt]
  have g := (generalized_oaxaca_blinder N m 0 (fun _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ _ => 0) (fun _ _ _ => 0) p).2.2.2 hs hg hp ha
    (fun _ _ _ => by simp [predictionUnbiased]) (fun _ => by simpa [popMean] using hz)
    (fun _ => by simpa using hz)
  have v0 (a : Fin 4) : ![(0 : ℝ), 0, 0, 0] a = 0 := by fin_cases a <;> rfl
  have hc := g.2.2 (fun _ => 0) (fun _ _ => 0)
    (fun _ => by simp [v0, popMean]) (fun _ _ => by simp [v0, popMean])
    ⟨0, fun _ a => by simp [v0, popMean]⟩
  simpa [generalizedOaxacaBlinder, imputedOutcome, ate, popMean] using hc.2.1

end DomainsTest.Biology.Epidemiology.GeneralizedOaxacaBlinder
