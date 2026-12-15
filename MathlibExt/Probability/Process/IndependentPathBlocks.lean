/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.InfinitePi

/-! # Laws of independent indexed arrays -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace ProbabilityTheory

/-- **Independent coordinate blocks after grouping an array.** For an independent array of
coordinates indexed by `ι × κ`, its `ι`-indexed array of full `κ`-blocks has the product of
its `κ`-block laws. Both index types may be infinite.

Source: derived here by currying the independent product law. -/
theorem iIndepFun.hasLaw_grouped_infinitePi {Ω ι κ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {X : ι × κ → Ω → E}
    {μ : ι → κ → Measure E} [∀ i j, IsProbabilityMeasure (μ i j)]
    (h : iIndepFun X P) (hm : ∀ p, Measurable (X p))
    (hX : ∀ i j, HasLaw (X (i, j)) (μ i j) P) :
    HasLaw (fun ω i j ↦ X (i, j) ω)
      (Measure.infinitePi fun i ↦ Measure.infinitePi (μ i)) P := by
  have h₁ : HasLaw (fun ω (p : ι × κ) ↦ X p ω)
      (Measure.infinitePi fun p : ι × κ ↦ μ p.1 p.2) P :=
    h.hasLaw_infinitePi (fun p : ι × κ ↦ hX p.1 p.2) (Measurable.of_eval hm).aemeasurable
  have h₂ := HasLaw.mk (MeasurableEquiv.curry ι κ E).measurable.aemeasurable
    (Measure.infinitePi_map_curry μ)
  exact h₂.comp h₁

/-- **A coordinate draw is independent of the entire strict prefix.**

Source: derived here by separating disjoint index sets in the infinite product. -/
theorem indepFun_prefix_eval_infinitePi {E : Type*} [MeasurableSpace E]
    (μ : ℕ → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (m : ℕ) :
    IndepFun (fun w (j : Fin m) ↦ w j.val) (fun w ↦ w m) (Measure.infinitePi μ) := by
  let S : Set ℕ := Iio m
  let T : Set ℕ := {m}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun i hi hit ↦ by
    have he : i = m := hit
    subst i
    exact (lt_irrefl m) hi
  have hI : iIndepFun (fun i (w : ℕ → E) ↦ w i) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have h := hI.indepFun_set S T hST (fun i ↦ measurable_pi_apply i)
  let left (x : S → E) (j : Fin m) := x ⟨j.val, j.isLt⟩
  let right (x : T → E) := x ⟨m, rfl⟩
  have hl : Measurable left := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hr : Measurable right := measurable_pi_apply _
  exact h.comp hl hr

end ProbabilityTheory
