/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.Raikov
import MathlibExt.Probability.Distributions.PoissonKernel
import MathlibExt.Probability.CramerDecomposition
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-! # Poisson decompositions and obstructions -/

noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.Raikov Set
open scoped NNReal
namespace MathlibExtTest.Probability.Raikov

private abbrev coin := bernoulliMeasure (0 : ℕ) 1 ⟨1 / 2, by constructor <;> norm_num⟩

-- No independent count can be added to a fair bit to produce an exact Poisson law.
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (r : ℝ≥0) :
    ¬ HasLaw (fun z : ℕ × ℕ ↦ z.1 + z.2) (poissonMeasure r) (coin.prod ν) := by
  intro h
  have hi : IndepFun Prod.fst Prod.snd (coin.prod ν) := indepFun_prod measurable_id measurable_id
  obtain ⟨s, _, _, hs, _, _, _, rate, _⟩ := (hasLaw_add_iff measurable_fst measurable_snd hi r).1 h
  rw [(measurePreserving_fst (μ := coin) (ν := ν)).map_eq] at rate
  norm_num [coin, bernoulliMeasure_real_apply] at rate
  have e := (measurePreserving_fst (μ := coin) (ν := ν)).map_eq.symm.trans hs.map_eq
  have bad := congrArg (fun μ : Measure ℕ ↦ μ.real {2}) e
  change coin.real {2} = (poissonMeasure s).real {2} at bad
  rw [poissonMeasure_real_singleton, rate] at bad
  norm_num [coin, bernoulliMeasure_real_apply] at bad
  linarith [Real.exp_pos (-1)]

-- Half-integer shifts need not vanish individually. Rates 2 and 3 give rate 5, with locations
-- -1 / 2 and +1 / 2 canceling. The translated theorem applies on the original product space.
example : let μ := (poissonMeasure 2).map (fun n : ℕ ↦ (-(1 / 2) : ℝ) + n)
    let ν := (poissonMeasure 3).map (fun n : ℕ ↦ (1 / 2 : ℝ) + n)
    HasLaw (fun z : ℝ × ℝ ↦ z.1 + z.2) ((poissonMeasure 5).map (Nat.cast : ℕ → ℝ)) (μ.prod ν) := by
  intro μ ν
  have hi : IndepFun Prod.fst Prod.snd (μ.prod ν) := indepFun_prod measurable_id measurable_id
  have eq := (hasLaw_add_shifted_iff measurable_fst measurable_snd hi 0 5).2
    ⟨-(1 / 2), 1 / 2, 2, 3, by norm_num, by norm_num, measurePreserving_fst.hasLaw,
      measurePreserving_snd.hasLaw⟩
  simpa only [zero_add, Pi.add_def] using eq

-- Zero total rate is admitted; both component rates have to be zero.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ}
    (mx : Measurable X) (my : Measurable Y) (hi : IndepFun X Y P)
    (h : HasLaw (X + Y) (poissonMeasure 0) P) :
    HasLaw X (poissonMeasure 0) P ∧ HasLaw Y (poissonMeasure 0) P := by
  obtain ⟨s, t, eq, hx, hy, _⟩ := (hasLaw_add_iff mx my hi 0).1 h
  obtain ⟨rfl, rfl⟩ := add_eq_zero.mp eq; exact ⟨hx, hy⟩

-- In the real forward direction a constant sum forces point masses, not necessarily at zero.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (mx : Measurable X) (my : Measurable Y) (hi : IndepFun X Y P) (c : ℝ)
    (h : X + Y =ᵐ[P] fun _ ↦ c) : ∃ a b : ℝ, a + b = c ∧
      X =ᵐ[P] (fun _ ↦ a) ∧ Y =ᵐ[P] (fun _ ↦ b) := by
  have point (a : ℝ) : (poissonMeasure 0).map (fun n : ℕ ↦ a + n) = Measure.dirac a := by
    rw [poissonMeasure_zero, Measure.map_dirac' (measurable_of_countable _)]; simp
  have sum : HasLaw (X + Y) ((poissonMeasure 0).map (fun n : ℕ ↦ c + n)) P :=
    (point c).symm ▸ hasLaw_dirac_of_ae_eq h
  obtain ⟨a, b, s, t, hab, hst, hx, hy⟩ := (hasLaw_add_shifted_iff mx my hi c 0).1 sum
  obtain ⟨rfl, rfl⟩ := add_eq_zero.mp hst
  rw [point] at hx hy
  exact ⟨a, b, hab, hx.ae_eq_of_dirac, hy.ae_eq_of_dirac⟩

-- The analytic lemma excludes a genuine quadratic exponential from linear exponential growth.
example : ¬ ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℂ, ‖Complex.exp (z ^ 2)‖ ≤ Real.exp (R * ‖z‖) := by
  rintro ⟨R, hR, h⟩
  have e := Complex.eq_exp_deriv_mul_of_norm_le_exp (f := fun z : ℂ ↦ Complex.exp (z ^ 2))
    (by fun_prop) (fun _ ↦ Complex.exp_ne_zero _) (by simp) hR h 1
  have d : deriv (fun z : ℂ ↦ Complex.exp (z ^ 2)) 0 = 0 := by
    simp
  rw [d] at e; have bad := congrArg norm e; simp [Complex.norm_exp] at bad

end MathlibExtTest.Probability.Raikov
