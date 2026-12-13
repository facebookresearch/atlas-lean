/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.ExtensionCardinality
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Tactic.Linarith

/-! # Counting arbitrary functions, continuous extensions, and encoded singular data -/

open Set ContinuousMap Cardinal Topology Filter TopologicalSpace

namespace ExtensionCardinalityTest

private theorem cantor_functions : #ℝ < #(ℝ → ℝ) := by
  rw [mk_arrow]; simp only [lift_id]
  exact (cantor #ℝ).trans_le (power_le_power_right (by rw [mk_real]; exact (nat_lt_continuum 2).le))

-- Jiří Lebl, Basic Analysis I, v6.3, §1.4, Exercise 1.4.10, p. 43, https://www.jirka.org/ra/.
-- The first statement uses Cantor's theorem (0.3.34) as requested. The second is the
-- accompanying footnote comparing the cardinality of continuous real functions with that of ℝ.
example : #ℝ < #(ℝ → ℝ) ∧ #C(ℝ, ℝ) = #ℝ := by
  refine ⟨cantor_functions, ?_⟩
  have hn : ¬ Dense (∅ : Set ℝ) := fun h ↦ by simpa using h 0
  have H := (mk_eqOn_fiber_dense_dichotomy (∅ : Set ℝ) (0 : C(ℝ, ℝ))).2 hn
  rw [mk_congr (Equiv.subtypeUnivEquiv (fun g : C(ℝ, ℝ) ↦ eqOn_empty g (0 : C(ℝ, ℝ))))] at H
  simpa [mk_real] using H

-- Dense samples determine any realizable data uniquely, even though the complement of the
-- sample itself is large. The theorem uses the complement of its closure instead.
example (f : C(ℝ, ℝ)) : #({g : C(ℝ, ℝ) // EqOn g f (range ((↑) : ℚ → ℝ))}) = 1 :=
  (mk_eqOn_fiber_dense_dichotomy _ f).1 Rat.denseRange_cast

-- Prescribing an entire closed half-line still leaves continuum many extensions.
example (f : C(ℝ, ℝ)) : #({g : C(ℝ, ℝ) // EqOn g f (Iic 0)}) = 𝔠 := by
  apply (mk_eqOn_fiber_dense_dichotomy _ f).2
  intro h
  have hx := h (1 : ℝ)
  rw [isClosed_Iic.closure_eq] at hx
  norm_num at hx

-- Reciprocal data off zero have no ordinary continuous extension. After compression and
-- multiplication by |x| they are encoded by a continuous perturbation vanishing at zero.
example : (¬ ∃ g : C(ℝ, ℝ), ∀ x ≠ 0, g x = x⁻¹) ∧
    ∃ h : C(ℝ, ℝ), h 0 = 0 ∧ ∀ x ≠ 0, h x = |x| * (orderIsoIooNegOneOne ℝ x⁻¹ : ℝ) := by
  constructor
  · rintro ⟨g, hg⟩
    have he : (fun x : ℝ ↦ x⁻¹) =ᶠ[𝓝[>] 0] g := by
      filter_upwards [self_mem_nhdsWithin] with x hx using (hg x (show 0 < x from hx).ne').symm
    exact not_tendsto_atTop_of_tendsto_nhds (g.continuous.continuousWithinAt (s := Ioi 0) (x := 0))
      (tendsto_inv_nhdsGT_zero.congr' he)
  · let w : C(ℝ, ℝ) := ⟨abs, continuous_abs⟩
    let U := {x | 0 < w x}
    let g : C(U, ℝ) := ⟨fun x ↦ (x.val)⁻¹, continuous_subtype_val.inv₀ (fun x ↦
      abs_pos.mp (show 0 < |x.val| from x.property))⟩
    obtain ⟨e, he⟩ := exists_strict_envelope_equiv w abs_nonneg
    exact ⟨(e g).val, (e g).property.1 0 (abs_zero), fun x hx ↦ he g ⟨x, abs_pos.mpr hx⟩⟩

private inductive Label
  | fixed
  | free (r : ℝ)

private instance : TopologicalSpace Label := ⊥
private instance : DiscreteTopology Label := ⟨rfl⟩
private noncomputable instance : MetricSpace Label := metrizableSpaceMetric Label

-- On a nonseparable discrete metric space, fixing one value leaves strictly more than
-- continuum many extensions, so the separability hypothesis in the dichotomy matters.
example : 𝔠 < #({g : C(Label, ℝ) // EqOn g (0 : Label → ℝ) {Label.fixed}}) := by
  let F (u : ℝ → ℝ) : {g : C(Label, ℝ) // EqOn g (0 : Label → ℝ) {Label.fixed}} :=
    ⟨⟨(fun x ↦ match x with | .fixed => 0 | .free r => u r), continuous_of_discreteTopology⟩,
      fun x hx ↦ by obtain rfl := mem_singleton_iff.mp hx; rfl⟩
  have hi : Function.Injective F := by
    intro u v h; funext r; exact DFunLike.congr_fun (congrArg Subtype.val h) (.free r)
  exact (mk_real ▸ cantor_functions).trans_le (mk_le_of_injective hi)

-- The nonsampled coordinates of a discrete space are genuinely free.
example : #({g : C(Label, ℝ) // EqOn g (0 : Label → ℝ) {Label.fixed}}) =
    #(↥({Label.fixed}ᶜ : Set Label) → ℝ) := by
  change #({g : C(Label, ℝ) // EqOn g (0 : C(Label, ℝ)) {Label.fixed}}) = _
  rw [mk_eqOn_fiber_eq_complement, (isClosed_discrete ({Label.fixed} : Set Label)).closure_eq]
  exact mk_congr ContinuousMap.equivFnOfDiscrete

end ExtensionCardinalityTest
