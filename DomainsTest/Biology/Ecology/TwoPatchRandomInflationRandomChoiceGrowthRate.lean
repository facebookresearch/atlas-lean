/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.TwoPatchRandomInflationRandomChoiceGrowthRate

open MeasureTheory ProbabilityTheory Filter Topology Set
open Domains.Biology.Ecology.TwoPatchPeriodicInflation (IsTwoPatchSolution)
open WantedExt.Biology.Ecology.TwoPatchRandomInflationWanted

namespace DomainsTest.Biology.Ecology.TwoPatchRandomInflationRandomChoiceGrowthRate

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {z₁ z₂ : ℕ → Ω → ℝ}

-- Rare good draws (`p₁ = p₂ = 1/4`, `ε = 1/2`, so `χ = -5/8 < 0`): almost surely, every solution
-- from `(1, 1)` has a growth rate in the first patch, and it is negative for every dispersal
-- rate and period.
example (hmeas : ∀ n, Measurable (z₁ n) ∧ Measurable (z₂ n))
    (hind : iIndepFun (Sum.elim z₁ z₂) P)
    (hval : ∀ n ω, (z₁ n ω = 1 ∨ z₁ n ω = -1) ∧ (z₂ n ω = 1 ∨ z₂ n ω = -1))
    (hp : ∀ n, P {ω | z₁ n ω = 1} = ENNReal.ofReal (1 / 4) ∧
      P {ω | z₂ n ω = 1} = ENNReal.ofReal (1 / 4)) :
    ∃ Λ : ℝ → ℝ → ℝ, (∀ m T, 0 < m → 0 < T → Λ m T < 0) ∧
      ∀ m T, 0 < m → 0 < T → ∀ᵐ ω ∂P, ∀ x : ℝ → ℝ × ℝ,
        IsTwoPatchSolution (fun t => z₁ ⌊t / T⌋₊ ω - 1 / 2) (fun t => z₂ ⌊t / T⌋₊ ω - 1 / 2) m x →
          x 0 = (1, 1) → Tendsto (fun t => Real.log (x t).1 / t) atTop (𝓝 (Λ m T)) := by
  obtain ⟨Λ, h1, h2, -⟩ := randomChoice_growthRate (ε := 1 / 2) (p₁ := 1 / 4) (p₂ := 1 / 4)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hmeas hind
    hval hp
  refine ⟨Λ, h2 (by norm_num), fun m T hm hT => ?_⟩
  filter_upwards [h1 m T hm hT (1, 1) one_pos one_pos] with ω hω
  exact fun x hx h0 => (hω.2 x hx h0).1

-- Frequent good draws (`p₁ = p₂ = 3/4`, `ε = 1/2`, so `χ = 3/8 > 0`): for small dispersal rates
-- the growth rate is positive for all long enough periods (inflation).
example (hmeas : ∀ n, Measurable (z₁ n) ∧ Measurable (z₂ n))
    (hind : iIndepFun (Sum.elim z₁ z₂) P)
    (hval : ∀ n ω, (z₁ n ω = 1 ∨ z₁ n ω = -1) ∧ (z₂ n ω = 1 ∨ z₂ n ω = -1))
    (hp : ∀ n, P {ω | z₁ n ω = 1} = ENNReal.ofReal (3 / 4) ∧
      P {ω | z₂ n ω = 1} = ENNReal.ofReal (3 / 4)) :
    ∃ Λ : ℝ → ℝ → ℝ, ∃ mstar, 0 < mstar ∧
      ∀ m, 0 < m → m < mstar → ∀ᶠ T in atTop, 0 < Λ m T := by
  obtain ⟨Λ, -, -, h3⟩ := randomChoice_growthRate (ε := 1 / 2) (p₁ := 3 / 4) (p₂ := 3 / 4)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hmeas hind
    hval hp
  obtain ⟨mstar, hmstar, h⟩ := h3 (by norm_num)
  refine ⟨Λ, mstar, hmstar, fun m hm hmm => ?_⟩
  obtain ⟨Tstar, hT⟩ := h m hm hmm
  exact eventually_atTop.2 ⟨Tstar, hT⟩

-- Asymmetric patches (`p₁ = 3/4`, `p₂ = 1/4`, `ε = 1/2`, so `χ = 1/8 > 0`): almost surely a
-- solution from any positive initial value exists, both densities have the same growth rate (so
-- the difference of their normalized logarithms vanishes), and it is positive for small
-- dispersal rates and long periods.
example (hmeas : ∀ n, Measurable (z₁ n) ∧ Measurable (z₂ n))
    (hind : iIndepFun (Sum.elim z₁ z₂) P)
    (hval : ∀ n ω, (z₁ n ω = 1 ∨ z₁ n ω = -1) ∧ (z₂ n ω = 1 ∨ z₂ n ω = -1))
    (hp : ∀ n, P {ω | z₁ n ω = 1} = ENNReal.ofReal (3 / 4) ∧
      P {ω | z₂ n ω = 1} = ENNReal.ofReal (1 / 4)) {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {x₀ : ℝ × ℝ} (h1 : 0 < x₀.1) (h2 : 0 < x₀.2) :
    ∃ Λ : ℝ → ℝ → ℝ, (∀ᵐ ω ∂P, (∃ x : ℝ → ℝ × ℝ, IsTwoPatchSolution
        (fun t => z₁ ⌊t / T⌋₊ ω - 1 / 2) (fun t => z₂ ⌊t / T⌋₊ ω - 1 / 2) m x ∧ x 0 = x₀) ∧
      ∀ x : ℝ → ℝ × ℝ, IsTwoPatchSolution (fun t => z₁ ⌊t / T⌋₊ ω - 1 / 2)
        (fun t => z₂ ⌊t / T⌋₊ ω - 1 / 2) m x → x 0 = x₀ →
          Tendsto (fun t => Real.log (x t).2 / t) atTop (𝓝 (Λ m T)) ∧
            Tendsto (fun t => Real.log (x t).1 / t - Real.log (x t).2 / t) atTop (𝓝 0)) ∧
      ∃ mstar : ℝ, 0 < mstar ∧ ∀ m' : ℝ, 0 < m' → m' < mstar → ∀ᶠ T' in atTop, 0 < Λ m' T' := by
  obtain ⟨Λ, h1', -, h3⟩ := randomChoice_growthRate (ε := 1 / 2) (p₁ := 3 / 4) (p₂ := 1 / 4)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hmeas hind
    hval hp
  refine ⟨Λ, ?_, ?_⟩
  · filter_upwards [h1' m T hm hT x₀ h1 h2] with ω hω
    refine ⟨hω.1, fun x hx h0 => ⟨(hω.2 x hx h0).2, ?_⟩⟩
    have h := (hω.2 x hx h0).1.sub (hω.2 x hx h0).2
    rwa [sub_self] at h
  · obtain ⟨mstar, hmstar, h⟩ := h3 (by norm_num)
    refine ⟨mstar, hmstar, fun m' hm' hmm' => ?_⟩
    obtain ⟨Tstar, hT'⟩ := h m' hm' hmm'
    exact eventually_atTop.2 ⟨Tstar, hT'⟩

end DomainsTest.Biology.Ecology.TwoPatchRandomInflationRandomChoiceGrowthRate
