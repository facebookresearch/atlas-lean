/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.VCG
import Mathlib.Tactic.NormNum

/-!
# Exercises: what does this welfare guarantee certify?

A buyer's report may determine what the market chooses and what the buyer pays.
Its *true value* is what counts toward the social objective and realized utility.
The exercises use the finite maximum directly rather than a quotient at zero.
Source: *Algorithmic Game Theory* (Cambridge, 2007), §§9.3 and 11.1–11.2.
-/

namespace AlgorithmicMechanismDesign.Exercises

open MathlibExt.GameTheory.MechanismDesign.VCG

private abbrev Profile (I O : Type) := I → O → ℝ

/-- A pointwise approximation certificate for reported inputs, evaluated on the specified
true profile. This is not a guarantee that an arbitrary misreport preserves welfare. -/
private def certifies {I O : Type} [Fintype I] (F : Finset O) (hF : F.Nonempty)
    (rule : Profile I O → O) (trueValues reports : Profile I O) (factor : ℝ) : Prop :=
  rule reports ∈ F ∧ 1 ≤ factor ∧ (∀ a ∈ F, 0 ≤ welfare trueValues a) ∧
    F.sup' hF (welfare trueValues) ≤ factor * welfare trueValues (rule reports)

/-- Prove the optimal-value comparison by proving one inequality for each feasible comparator. -/
example {I O : Type} [Fintype I] (F : Finset O) (hF : F.Nonempty) (rule : Profile I O → O)
    (v reports : Profile I O) (α : ℝ) (hf : rule reports ∈ F) (hα : 1 ≤ α)
    (hn : ∀ a ∈ F, 0 ≤ welfare v a) : certifies F hF rule v reports α ↔
    ∀ a ∈ F, welfare v a ≤ α * welfare v (rule reports) := by
  constructor
  · exact fun h ↦ (Finset.sup'_le_iff _ _).mp h.2.2.2
  · exact fun h ↦ ⟨hf, hα, hn, (Finset.sup'_le_iff _ _).mpr h⟩

/-- Sum realized bidder utility and seller revenue, holding the true values fixed while
both the chosen outcome and the payments are determined by the reports. -/
example {I O : Type} [Fintype I] (rule : Profile I O → O) (pay : Profile I O → I → ℝ)
    (v reports : Profile I O) :
    (∑ i, (v i (rule reports) - pay reports i)) + ∑ i, pay reports i = welfare v (rule reports) := by
  rw [Finset.sum_sub_distrib, sub_add_cancel, welfare]

private def values (_ : Unit) (deliver : Bool) : ℝ := if deliver then 9 else 0
private def reports (_ : Unit) (deliver : Bool) : ℝ := if deliver then 4 else 0
private noncomputable def deliver (r : Profile Unit Bool) : Bool := decide (2 ≤ r () true)

/-- The buyer reports 4 for service, values it at 9 and pays 2. The three market totals
are 9, 7, and 2; reported welfare is 4, not 9. -/
example : welfare values (deliver reports) = 9 ∧ welfare reports (deliver reports) = 4 ∧
    (∑ i, (values i (deliver reports) - 2)) = 7 ∧
    welfare values (deliver reports) ≠ ∑ _ : Unit, (2 : ℝ) := by
  norm_num [values, reports, deliver, welfare]

/-- Removing service from the feasible menu prevents certification even if its numerical
welfare exceeds that of every feasible outcome. -/
example : ¬certifies {false} (Finset.singleton_nonempty _) deliver values reports 1 := by
  intro h
  have hm := h.1
  norm_num [deliver, reports] at hm

/-- Even in the zero market, a factor below one fails the chosen convention. -/
example : ¬certifies Finset.univ Finset.univ_nonempty deliver (fun _ _ ↦ 0) reports (1/2) := by
  norm_num [certifies]

/-- At factor one, the zero-instance test makes sense without dividing by zero. -/
example : certifies Finset.univ Finset.univ_nonempty deliver (fun _ _ ↦ 0) reports 1 := by
  simp [certifies, welfare]

/-- Returning no service at the positive-value profile has no finite approximation factor. -/
example (α : ℝ) : ¬certifies Finset.univ Finset.univ_nonempty (fun _ ↦ false) values reports α := by
  intro h
  have hcmp := (Finset.sup'_le_iff _ _).mp h.2.2.2 true (Finset.mem_univ _)
  norm_num [values, welfare] at hcmp

end AlgorithmicMechanismDesign.Exercises
