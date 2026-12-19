/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.SwitchingLotkaVolterra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Tests for randomly switched Lotka–Volterra systems

* A concrete pair of systems with the common equilibrium `(1, 1)`: the fields, the equilibrium,
  the non-collinearity hypothesis at a point, and a pair of proportional systems for which it
  fails everywhere.
* The switching chain: the stationary distribution, the transition probabilities at time `0`, the
  row sums, and stationarity of `π`.
* The Euclidean distance and the exit time of two simple paths.
* A use of `switching_prevents_convergence`: almost surely the prey density does not converge.
-/

namespace DomainsTest.Biology.Dynamics.SwitchingLotkaVolterra

open MeasureTheory Filter Topology WantedExt.Biology.SwitchingLotkaVolterraWanted

/-- Two systems with the common equilibrium `(1, 1)`: `F⁰ = (x (1 - y), y (-1 + x))` and
`F¹ = (x (2 - 2 y), y (-3 + 3 x))`, with unit jump rates. -/
private noncomputable def params : Params where
  a := ![1, 2]
  b := ![1, 2]
  c := ![1, 3]
  d := ![1, 3]
  k := ![1, 1]
  a_pos i := by fin_cases i <;> norm_num
  b_pos i := by fin_cases i <;> norm_num
  c_pos i := by fin_cases i <;> norm_num
  d_pos i := by fin_cases i <;> norm_num
  k_pos i := by fin_cases i <;> norm_num
  common := by norm_num

-- The two fields.
example (z : ℝ × ℝ) : params.field 0 z = (z.1 * (1 - z.2), z.2 * (-1 + z.1)) := by
  simp [Params.field, params]

example (z : ℝ × ℝ) : params.field 1 z = (z.1 * (2 - 2 * z.2), z.2 * (-3 + 3 * z.1)) := by
  simp [Params.field, params]

-- The common equilibrium is `(1, 1)` and both fields vanish there.
example : params.equilibrium = (1, 1) := by
  simp [Params.equilibrium, params]

example (i : Fin 2) : params.field i params.equilibrium = 0 := by
  fin_cases i <;> simp [Params.field, Params.equilibrium, params]

-- The fields are not collinear at `(2, 2)`.
example : ∃ z : ℝ × ℝ, 0 < z.1 ∧ 0 < z.2 ∧
    (params.field 0 z).1 * (params.field 1 z).2 - (params.field 0 z).2 * (params.field 1 z).1 ≠ 0 :=
  ⟨(2, 2), by norm_num, by norm_num, by norm_num [Params.field, params]⟩

/-- Two proportional systems with the common equilibrium `(1, 1)`. -/
private noncomputable def propParams : Params where
  a := ![1, 2]
  b := ![1, 2]
  c := ![1, 2]
  d := ![1, 2]
  k := ![1, 1]
  a_pos i := by fin_cases i <;> norm_num
  b_pos i := by fin_cases i <;> norm_num
  c_pos i := by fin_cases i <;> norm_num
  d_pos i := by fin_cases i <;> norm_num
  k_pos i := by fin_cases i <;> norm_num
  common := by norm_num

-- For proportional systems the non-collinearity hypothesis fails at every point.
example : ¬ ∃ z : ℝ × ℝ, 0 < z.1 ∧ 0 < z.2 ∧ (propParams.field 0 z).1 * (propParams.field 1 z).2 -
    (propParams.field 0 z).2 * (propParams.field 1 z).1 ≠ 0 := by
  rintro ⟨z, -, -, h⟩
  apply h
  simp only [Params.field, propParams]
  norm_num
  ring

-- The stationary distribution of the switching chain with unit rates is uniform.
example (j : Fin 2) : params.statDist j = 1 / 2 := by
  fin_cases j <;> norm_num [Params.statDist, params]

-- At time `0` the transition probabilities are those of the identity.
example (i j : Fin 2) : params.transProb i j 0 = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [Params.transProb, Params.statDist, params]

-- The rows of the transition matrix sum to `1`.
example (p : Params) (i : Fin 2) (t : ℝ) : p.transProb i 0 t + p.transProb i 1 t = 1 := by
  have h := p.k_pos 0
  have h' := p.k_pos 1
  fin_cases i <;> simp [Params.transProb, Params.statDist] <;> field_simp <;> ring

-- The stationary distribution is stationary.
example (p : Params) (j : Fin 2) (t : ℝ) :
    p.statDist 0 * p.transProb 0 j t + p.statDist 1 * p.transProb 1 j t = p.statDist j := by
  have h := p.k_pos 0
  have h' := p.k_pos 1
  fin_cases j <;> simp [Params.transProb, Params.statDist] <;> field_simp <;> ring

-- The Euclidean distance, not the maximum distance of `ℝ × ℝ`.
example : Params.euclidDist (3, 4) (0, 0) = 5 := by
  rw [Params.euclidDist, show ((3 : ℝ) - 0) ^ 2 + ((4 : ℝ) - 0) ^ 2 = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

-- A path that stays at the equilibrium never leaves the `ε`-ball.
example {ε : ℝ} (hε : 0 < ε) :
    params.exitTime (fun (_ : Unit) (_ : ℝ) => params.equilibrium) ε () = ⊤ := by
  rw [Params.exitTime, sInf_eq_top]
  rintro r ⟨t, -, -, h⟩
  simp [Params.euclidDist] at h
  linarith

-- A path that starts outside the `ε`-ball exits at time `0`.
example : params.exitTime (fun (_ : Unit) (_ : ℝ) => ((4 : ℝ), (5 : ℝ))) 5 () = 0 := by
  apply le_antisymm _ zero_le
  apply sInf_le
  refine ⟨0, le_rfl, by simp, ?_⟩
  rw [Params.euclidDist, show params.equilibrium = (1, 1) by simp [Params.equilibrium, params],
    show ((4 : ℝ) - 1) ^ 2 + ((5 : ℝ) - 1) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- Almost surely the prey density does not converge.
example (p : Params)
    (hnoncoll : ∃ z : ℝ × ℝ, 0 < z.1 ∧ 0 < z.2 ∧
      (p.field 0 z).1 * (p.field 1 z).2 - (p.field 0 z).2 * (p.field 1 z).1 ≠ 0)
    {Ω : Type} [MeasurableSpace Ω]
    (X : Ω → ℝ → ℝ × ℝ) (I : Ω → ℝ → Fin 2)
    (law : (ℝ × ℝ) → Fin 2 → Measure Ω)
    (hprob : ∀ x i, IsProbabilityMeasure (law x i))
    (hXmeas : Measurable (Function.uncurry X))
    (hImeas : Measurable (Function.uncurry I))
    (hinit : ∀ x i, ∀ᵐ ω ∂(law x i), X ω 0 = x ∧ I ω 0 = i)
    (hpos : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ t, 0 ≤ t → 0 < (X ω t).1 ∧ 0 < (X ω t).2)
    (hcont : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ContinuousOn (X ω) (Set.Ici 0))
    (hjumps : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ T : ℝ, 0 ≤ T →
        ∃ J : Finset ℝ, ∀ t ∈ Set.Icc 0 T, t ∉ J → ContinuousAt (I ω) t)
    (hode : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ t, 0 ≤ t → ContinuousAt (I ω) t →
        HasDerivAt (X ω) (p.field (I ω t) (X ω t)) t)
    (hswitch : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ (t : ℕ → ℝ), StrictMono t → 0 ≤ t 0 →
      ∀ (s : ℕ → Fin 2), ∀ n : ℕ,
        (law x i).real {ω | ∀ j ≤ n, I ω (t j) = s j} =
          p.transProb i (s 0) (t 0) *
            ∏ j ∈ Finset.range n, p.transProb (s j) (s (j + 1)) (t (j + 1) - t j))
    (x₀ : ℝ × ℝ) (hx₁ : 0 < x₀.1) (hx₂ : 0 < x₀.2) (hx₀ : x₀ ≠ p.equilibrium) (i : Fin 2) :
    ∀ᵐ ω ∂(law x₀ i), ∀ c : ℝ, ¬ Tendsto (fun t => (X ω t).1) atTop (𝓝 c) := by
  filter_upwards [(switching_prevents_convergence p hnoncoll X I law hprob hXmeas hImeas hinit
    hpos hcont hjumps hode hswitch).2 x₀ hx₁ hx₂ hx₀ i] with ω hω c hc
  have h : Tendsto (fun t => ((X ω t).1 : EReal)) atTop (𝓝 (c : EReal)) :=
    (continuous_coe_real_ereal.tendsto c).comp hc
  have := h.limsup_eq
  rw [hω.1] at this
  exact EReal.coe_ne_top c this.symm

end DomainsTest.Biology.Dynamics.SwitchingLotkaVolterra
