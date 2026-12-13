/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.LongestMatchFirstOrder
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-! # Shifted windows and the first-order limit for fair binary words -/

namespace DomainsTest.Biology.ComputationalBiology.LongestMatchFirstOrder

open MeasureTheory ProbabilityTheory Filter Topology Set
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)
open WantedExt.Biology.ComputationalBiology.LongestMatchShiftsWanted
open scoped ENNReal

-- The best match really can require unequal starts. The two words below never agree
-- at the same position, but their length-(n+1) prefixes have a common block of length n.
example (n : ℕ) : longestMatch id Nat.succ (n + 1) = n := by
  let S : Set ℕ := {l | ∃ i j, i + l ≤ n + 1 ∧ j + l ≤ n + 1 ∧ MatchAt id Nat.succ i j l}
  have member : n ∈ S := ⟨1, 0, by omega, by omega, fun k _ _ => by simp; omega⟩
  have bound : ∀ l ∈ S, l ≤ n := by
    rintro l ⟨i, j, hi, hj, h⟩
    by_contra! big
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    have bad := h 1 le_rfl (by omega); simp at bad
  exact le_antisymm (csSup_le ⟨n, member⟩ bound) (le_csSup ⟨n, bound⟩ member)

private noncomputable def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance : IsProbabilityMeasure coin := by
  constructor; norm_num [coin]; exact ENNReal.inv_two_add_inv_two

private abbrev Index := ℕ ⊕ ℕ
private abbrev Sample := Index → Bool
private noncomputable def law : Measure Sample := Measure.infinitePi fun _ : Index => coin
private instance : IsProbabilityMeasure law := by unfold law; infer_instance
private def Z (i : Index) (ω : Sample) := ω i

private lemma iid : IIDLetters law Z := by
  refine ⟨fun _ => measurable_pi_apply _, ?_, fun _ => ?_⟩
  · exact (iIndepFun_infinitePi (P := fun _ : Index => coin) (X := fun _ => id)
      (fun _ => measurable_id)).precomp
        (Sum.map_injective.mpr ⟨Nat.succ_injective, Nat.succ_injective⟩)
  · exact ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : Index => coin) _).trans
        (Measure.infinitePi_map_eval (fun _ : Index => coin) _).symm⟩

private lemma fair_match : matchProb law Z = 1 / 2 := by
  let E (b : Bool) := (Z (.inl 1) ⁻¹' {b}) ∩ (Z (.inr 1) ⁻¹' {b})
  have union : {ω | Z (.inl 1) ω = Z (.inr 1) ω} = E false ∪ E true := by
    ext ω; change (_ = _) ↔ (_ = false ∧ _ = false) ∨ (_ = true ∧ _ = true)
    cases Z (.inl 1) ω <;> cases Z (.inr 1) ω <;> decide
  have dis : Disjoint (E false) (E true) :=
    disjoint_left.mpr fun _ a b => Bool.noConfusion (a.1.symm.trans b.1)
  have letters (i : Index) : Measurable (Z i) := measurable_pi_apply i
  have meas (b) : MeasurableSet (E b) := ((letters (.inl 1)) (measurableSet_singleton b)).inter
    ((letters (.inr 1)) (measurableSet_singleton b))
  have marg (i : Index) (b : Bool) : law (Z i ⁻¹' {b}) = 1 / 2 := by
    rw [show law (Z i ⁻¹' {b}) = coin {b} from
      (measurePreserving_eval_infinitePi (fun _ : Index => coin) i).measure_preimage
        (measurableSet_singleton _).nullMeasurableSet]
    cases b <;> norm_num [coin]
  have both (b : Bool) : law.real (E b) = 1 / 4 := by
    have ind : IndepFun (Z (.inl 1)) (Z (.inr 1)) law :=
      iid.indep.indepFun (i := Sum.inl 0) (j := Sum.inr 0) (by decide)
    dsimp only [E, measureReal_def]
    rw [ind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
      (measurableSet_singleton _), marg, marg]; norm_num
  rw [matchProb, union, measureReal_union dis (meas true), both, both]; norm_num

example : ∀ᵐ ω ∂law, Tendsto (fun n : ℕ => (M Z n ω : ℝ) / Real.logb 2 n) atTop (𝓝 2) := by
  have h := ae_tendsto_longestMatch_div_log law Z iid
    (by rw [fair_match]; norm_num) (by rw [fair_match]; norm_num)
  norm_num [fair_match] at h
  exact h

end DomainsTest.Biology.ComputationalBiology.LongestMatchFirstOrder
