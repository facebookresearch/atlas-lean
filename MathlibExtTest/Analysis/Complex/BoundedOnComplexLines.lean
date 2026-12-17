/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.BoundedOnComplexLines
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

namespace MathlibExt.Analysis.ComplexLines.Test

private def v₀ : Fin 2 → ℂ := ![1, 0]
private def v₁ : Fin 2 → ℂ := ![0, 1]
private def axis₀ := Submodule.span ℂ {v₀}
private def axis₁ := Submodule.span ℂ {v₁}

private lemma line₀ : IsOriginLine axis₀ := by
  refine ⟨v₀, ?_, rfl⟩
  intro h
  simpa [v₀] using congrFun h (0 : Fin 2)

private lemma line₁ : IsOriginLine axis₁ := by
  refine ⟨v₁, ?_, rfl⟩
  intro h
  simpa [v₁] using congrFun h (1 : Fin 2)

-- The zero submodule is not a line even though every function is bounded on it.
example : ¬ IsOriginLine (⊥ : Submodule ℂ (Fin 2 → ℂ)) := by
  rintro ⟨v, hv, h⟩
  have hvspan : v ∈ Submodule.span ℂ {v} := Submodule.subset_span (Set.mem_singleton v)
  rw [← h] at hvspan
  exact hv (by simpa using hvspan)

-- The bound must hold on the unbounded line, not just at the origin or on its unit vectors.
example : ¬ BoundedOnLine (fun x : Fin 2 → ℂ ↦ x 0) axis₀ := by
  rintro ⟨C, hC⟩
  let t : ℝ := |C| + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hmem : (t : ℂ) • v₀ ∈ axis₀ :=
    axis₀.smul_mem _ (Submodule.subset_span (Set.mem_singleton v₀))
  have h := hC _ hmem
  have htC : t ≤ C := by simpa [v₀, Complex.norm_real, abs_of_nonneg ht] using h
  dsimp [t] at htC
  linarith [le_abs_self C]

-- A single nonconstant witness must be bounded on both prescribed lines.
example : ∃ f : (Fin 2 → ℂ) → ℂ,
    Differentiable ℂ f ∧ (∃ w, f w ≠ f 0) ∧ BoundedOnLine f axis₀ ∧ BoundedOnLine f axis₁ := by
  classical
  let s : Finset (Submodule ℂ (Fin 2 → ℂ)) := {axis₀, axis₁}
  obtain ⟨f, hf, hne, hb⟩ := exists_nonconstant_entire_bounded_on_finite_lines (by decide) s (by
    intro L hL
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl
    · exact line₀
    · exact line₁)
  exact ⟨f, hf, hne, hb axis₀ (by simp [s]), hb axis₁ (by simp [s])⟩

-- No nonemptiness assumption on the finite collection is needed.
example : ∃ f : (Fin 2 → ℂ) → ℂ, Differentiable ℂ f ∧ (∃ w, f w ≠ f 0) := by
  obtain ⟨f, hf, hne, _⟩ := exists_nonconstant_entire_bounded_on_finite_lines (n := 2)
    (by decide) ∅ (by simp)
  exact ⟨f, hf, hne⟩

end MathlibExt.Analysis.ComplexLines.Test
