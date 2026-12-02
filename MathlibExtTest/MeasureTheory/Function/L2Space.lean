/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Tests for equality in the Cauchy-Schwarz inequality for integrals

Proportional functions attain the bound, and two orthogonal indicator functions on a two-point
space do not, so neither is a multiple of the other.
-/

@[expose] public section

open MeasureTheory

namespace MathlibExtTest.MeasureTheory.L2Space

/-- Use: a multiple of a square-integrable function attains the Cauchy-Schwarz bound. -/
example {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ} (hg : MemLp g 2 μ) (c : ℝ) :
    |∫ x, c * g x * g x ∂μ| = √((∫ x, (c * g x) ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ) :=
  (abs_integral_mul_eq_sqrt_iff (hg.const_mul c) hg).2 (Or.inl ⟨c, Filter.EventuallyEq.rfl⟩)

private def f : Fin 2 → ℝ := ![1, 0]
private def g : Fin 2 → ℝ := ![0, 1]

private theorem memLp_two (h : Fin 2 → ℝ) : MemLp h 2 (Measure.count : Measure (Fin 2)) :=
  MemLp.of_discrete

/-- Boundary: two orthogonal indicators on a two-point space give `|∫ f g| = 0 < 1`, so the
equality case shows that neither is almost everywhere a multiple of the other. -/
example : ¬ ∃ c : ℝ, f =ᵐ[(Measure.count : Measure (Fin 2))] fun x ↦ c * g x := by
  intro h
  have := (abs_integral_mul_eq_sqrt_iff (memLp_two f) (memLp_two g)).2 (Or.inl h)
  simp [integral_fintype, f, g, Fin.sum_univ_two] at this

end MathlibExtTest.MeasureTheory.L2Space
