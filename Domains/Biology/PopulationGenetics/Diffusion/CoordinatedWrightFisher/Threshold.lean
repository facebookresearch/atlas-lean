/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.CoordinatedWrightFisher.Generators
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The recurrence condition with extended logarithmic rates -/

open MeasureTheory Set
open scoped unitInterval ENNReal NNReal

@[expose] public section

namespace Domains.Biology.PopulationGenetics.CoordinatedWrightFisher

/-- Nonnegative logarithmic rate density. At zero the density grows like `1/z`, and at
one the logarithm diverges; both endpoints must be assigned infinity. Real totalized
logarithm and division would instead silently erase those atoms.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.3)](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def logDensity (z : I) : ℝ≥0∞ :=
  if z = 0 ∨ z = 1 then ⊤ else ENNReal.ofReal (-Real.log (1 - (z : ℝ)) / (z : ℝ) ^ 2)

/-- Logarithmic coalescence cost, possibly infinite. This is not the Bochner integral
of a real-valued extension to the endpoints.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, (2.3) and Lemma 4.7](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def coalescenceCost (Λ : Measure I) : ℝ≥0∞ := ∫⁻ z, logDensity z ∂Λ

/-- A positive atom at either endpoint forces an infinite logarithmic cost, even if
the remaining part of the measure has finite cost.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.3)](https://arxiv.org/abs/2407.01242v2).

This follows by comparing the integrand with infinity on the singleton atom. -/
theorem coalescenceCost_eq_top_of_atom (Λ : Measure I) (z : I) (hz : z = 0 ∨ z = 1)
    (hΛ : Λ {z} ≠ 0) : coalescenceCost Λ = ⊤ := by
  apply top_unique
  rw [← ENNReal.top_mul hΛ, ← lintegral_indicator_const (measurableSet_singleton z)]
  apply lintegral_mono
  intro y
  by_cases hy : y = z
  · subst y
    simp [logDensity, hz]
  · simp [hy]

/-- Sampling the threshold density against a point mass gives its value, not a
truncated rate. In particular a pure Kingman atom and a pure full merger both pass
any finite selection burden in the recurrence inequality.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, (2.3) and discussion of condition (2.15)](https://arxiv.org/abs/2407.01242v2).

The formula follows by the Dirac integral. -/
theorem coalescenceCost_dirac (z : I) : coalescenceCost (Measure.dirac z) = logDensity z := by
  exact lintegral_dirac z _

/-- The `1/z` singularity is a lower bound for the logarithmic kernel on `(0,1)`.
It distinguishes integrability of the recurrence cost from finiteness of `Λ` itself.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.3)](https://arxiv.org/abs/2407.01242v2).

The estimate is derived from `log(1-z) ≤ -z`. -/
theorem inverse_le_logDensity (z : I) : (ENNReal.ofReal (z : ℝ))⁻¹ ≤ logDensity z := by
  by_cases hz : z = 0 ∨ z = 1
  · simp [logDensity, hz]
  have h0 : 0 < (z : ℝ) := lt_of_le_of_ne z.2.1 (fun h => hz (Or.inl (Subtype.ext h.symm)))
  have h1 : (z : ℝ) < 1 := lt_of_le_of_ne z.2.2 (fun h => hz (Or.inr (Subtype.ext h)))
  have hlog : (z : ℝ) ≤ -Real.log (1 - (z : ℝ)) := by
    linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr h1)]
  rw [logDensity, ite_eq_right hz, ← ENNReal.ofReal_inv_of_pos h0]
  apply ENNReal.ofReal_le_ofReal
  calc
    (z : ℝ)⁻¹ = (z : ℝ) / (z : ℝ) ^ 2 := by field_simp [h0.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hlog (sq_nonneg _)

/-- An infinite reciprocal moment forces infinite logarithmic cost, even for a finite
atom-free measure. This criterion does not require the individual Poisson rate to be finite.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.3)](https://arxiv.org/abs/2407.01242v2).

The result follows by integrating the preceding lower bound. -/
theorem coalescenceCost_eq_top_of_inverse (Λ : Measure I)
    (h : (∫⁻ z, (ENNReal.ofReal (z : ℝ))⁻¹ ∂Λ) = ⊤) : coalescenceCost Λ = ⊤ := by
  apply top_unique
  rw [← h]
  exact lintegral_mono inverse_le_logDensity

/-- Selection burden in the strict drift criterion: branching adds `l-1` lines and
coordinated selection adds its open-interval mass. No division by cost is used.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.3)](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def burden (P : Model) : ℝ≥0∞ :=
  (∑ l ∈ Finset.Icc 2 P.kappa, (P.beta l : ℝ≥0∞) * (l - 1 : ℕ)) +
    P.environment (Ioo (-1 : ℝ) 1)

/-- Strict recurrence criterion, well defined even at zero or infinite neutral cost.
It is a sufficient condition attached to a particular Bernstein selection representation.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.3) and Remark 2.8](https://arxiv.org/abs/2407.01242v2). -/
def RecurrenceCriterion (P : Model) : Prop :=
  burden P < coalescenceCost P.reproduction + P.mutation (Ioo (-1 : ℝ) 1) +
    (P.theta true : ℝ≥0∞) + (P.theta false : ℝ≥0∞)

/-- Absence of effective mutation in either mechanism. Only the open interval is used
by the model, so inert endpoint mass in the ambient measure is ignored.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.4) and (2.1)](https://arxiv.org/abs/2407.01242v2). -/
def NoMutation (P : Model) : Prop := P.theta true = 0 ∧ P.theta false = 0 ∧
  P.mutation (Ioo (-1 : ℝ) 1) = 0

/-- Each type is supplied by positive individual mutation or by coordinated mutation
with marks of the corresponding sign.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.5)](https://arxiv.org/abs/2407.01242v2). -/
def BidirectionalMutation (P : Model) : Prop :=
  (∀ b, 0 < (P.theta b : ℝ≥0∞) +
    P.mutation (if b then Ioo (0 : ℝ) 1 else Ioo (-1 : ℝ) 0))

end Domains.Biology.PopulationGenetics.CoordinatedWrightFisher
