/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pseudo-first-order approach to binding equilibrium

With the free ligand concentration clamped at `c`, the complex concentration of one-step binding
`R + L ⇌ RL` solves a constant-input relaxation equation. `pseudoFirstOrder_binding` gives its
explicit exponential approach to equilibrium at the observed rate `k_obs = k_on c + k_off`, the
half-time property and the lower bound `k_obs ≥ k_off`.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.PseudoFirstOrderBinding

open Real MathlibExt.Biology.Biophysics.CompartmentKinetics

/-- **Pseudo-first-order approach to binding equilibrium.** Let `k_on, k_off > 0`,
`K_d = k_off / k_on`, total receptor `R_T > 0`, clamped free ligand concentration `c ≥ 0`,
observed rate `k_obs = k_on c + k_off` and initial complex concentration `y₀ ∈ [0, R_T]`. Let
`y : ℝ → ℝ` with `y(0) = y₀` solve `y' = k_on c R_T - k_obs y` on `[0, ∞)` (`IsSolution`), and
let `y_∞ = R_T c / (c + K_d)`. Then:

1. for every `t ≥ 0`, `y(t) = y_∞ + (y₀ - y_∞) e^{-k_obs t}` and `0 ≤ y(t) ≤ R_T`; and
   `y_∞ / R_T = c / (K_d + c)`, the equilibrium occupancy at free ligand `c`;
2. for every `t ≥ 0`, `y(t + ln 2 / k_obs) - y_∞ = (y(t) - y_∞) / 2`, and after five half-times
   `y(5 ln 2 / k_obs) - y_∞ = (y₀ - y_∞) / 32`; moreover `k_obs ≥ k_off`, with equality if and
   only if `c = 0`.

Sources: E. C. Hulme and M. A. Trevethick, "Ligand binding assays at equilibrium: validation and
interpretation", British Journal of Pharmacology 161(6) (2010), 1219–1237,
https://doi.org/10.1111/j.1476-5381.2009.00604.x, "Time-course of binding and dissociation";
I. Jarmoskaite, I. AlSadhan, P. P. Vaidyanathan and D. Herschlag, "How to measure and evaluate
binding affinities", eLife 9 (2020), e57264, https://doi.org/10.7554/eLife.57264,
"Vary incubation time to test for equilibration". -/
theorem pseudoFirstOrder_binding {kon koff RT c y₀ : ℝ} (hkon : 0 < kon) (hkoff : 0 < koff)
    (hRT : 0 < RT) (hc : 0 ≤ c) (hy₀ : 0 ≤ y₀) (hy₀RT : y₀ ≤ RT) (y : ℝ → ℝ) (hy0 : y 0 = y₀)
    (hy : IsSolution (kon * c + koff) (kon * c * RT) y) :
    let Kd := koff / kon
    let kobs := kon * c + koff
    let yinf := RT * c / (c + Kd)
    ((∀ t : ℝ, 0 ≤ t → y t = yinf + (y₀ - yinf) * exp (-kobs * t) ∧ 0 ≤ y t ∧ y t ≤ RT) ∧
      yinf / RT = c / (Kd + c)) ∧
    ((∀ t : ℝ, 0 ≤ t → y (t + log 2 / kobs) - yinf = (y t - yinf) / 2) ∧
      y (5 * (log 2 / kobs)) - yinf = (y₀ - yinf) / 32 ∧
      koff ≤ kobs ∧ (kobs = koff ↔ c = 0)) := by
  intro Kd kobs yinf
  have hkobs : 0 < kobs := by positivity
  have hKd : 0 < Kd := by positivity
  have hss : kon * c * RT / kobs = yinf := by
    simp only [yinf, kobs, Kd]
    field_simp
  -- The explicit solution.
  have hsol (t : ℝ) (ht : 0 ≤ t) : y t = yinf + (y₀ - yinf) * exp (-kobs * t) := by
    rw [hy.eq_amount ht, hy0, amount_eq_of_ne_zero hkobs.ne', hss]
  have hyinf : yinf ≤ RT := by
    simp only [yinf]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hyinf0 : 0 ≤ yinf := by positivity
  refine ⟨⟨fun t ht => ⟨hsol t ht, ?_, ?_⟩, ?_⟩, fun t ht => ?_, ?_, by simp only [kobs]; nlinarith,
    ?_⟩
  · rw [hy.eq_amount ht, hy0]
    exact amount_nonneg hkobs.le (by positivity) hy₀ ht
  · rw [hsol t ht]
    have he : exp (-kobs * t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have he0 : 0 < exp (-kobs * t) := exp_pos _
    nlinarith
  · simp only [yinf]
    field_simp
    ring
  · rw [hsol _ (by positivity), hsol t ht]
    have : -kobs * (t + log 2 / kobs) = -kobs * t - log 2 := by field_simp; ring
    rw [this, exp_sub, exp_log two_pos]
    ring
  · rw [hsol _ (by positivity)]
    have : -kobs * (5 * (log 2 / kobs)) = -((5 : ℕ) * log 2) := by
      field_simp
      push_cast
      ring
    rw [this, exp_neg, exp_nat_mul, exp_log two_pos]
    norm_num
    ring
  · simp only [kobs]
    constructor
    · intro h
      have : kon * c = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hkon.ne'
      · exact h
    · intro h
      rw [h]
      ring

end Domains.Biology.Biochemistry.PseudoFirstOrderBinding
