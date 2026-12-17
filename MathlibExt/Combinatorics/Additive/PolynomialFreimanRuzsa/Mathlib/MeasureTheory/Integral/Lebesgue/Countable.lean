/-
Copyright: neither this file nor the license of its source project names a copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: the contributors to the PFR project (https://github.com/teorth/pfr).
-/

/-
Source port of `PFR/Mathlib/MeasureTheory/Integral/Lebesgue/Countable.lean` from the PFR project
(https://github.com/teorth/pfr), commit 54dc86a9c2eb28daf5b9f7593205cdc12345f27c.
Modifications: change import paths, from `PFR.` to
`MathlibExt.Combinatorics.Additive.PolynomialFreimanRuzsa.`.
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

public section

open ENNReal

namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
variable [MeasurableSingletonClass α]

-- TODO: Change RHS of `lintegral_fintype`
lemma lintegral_eq_sum (μ : Measure α) (f : α → ℝ≥0∞) [Fintype α] :
    ∫⁻ x, f x ∂μ = ∑ x, μ {x} * f x := by
  simp_rw [lintegral_fintype, mul_comm]

lemma lintegral_eq_tsum (μ : Measure α) (f : α → ℝ≥0∞) [Countable α] :
    ∫⁻ x, f x ∂μ = ∑' x, μ {x} * f x := by
  simp_rw [lintegral_countable', mul_comm]

-- TODO: Change RHS of `lintegral_finset`
lemma setLIntegral_eq_sum (μ : Measure α) (s : Finset α) (f : α → ℝ≥0∞) :
    ∫⁻ x in s, f x ∂μ = ∑ x ∈ s, μ {x} * f x := by
  simp_rw [mul_comm, lintegral_finset]

lemma lintegral_eq_single (μ : Measure α) (a : α) (f : α → ℝ≥0∞) (ha : ∀ b ≠ a, f b = 0) :
    ∫⁻ x, f x ∂μ = f a * μ {a} := by
  rw [← lintegral_add_compl f (.singleton _), lintegral_singleton,
    setLIntegral_congr_fun (.compl <| .singleton a), lintegral_zero, add_zero]
  simp +contextual [Set.EqOn, ha]

end MeasureTheory
