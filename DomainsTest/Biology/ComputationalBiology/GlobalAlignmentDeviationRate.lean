/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.GlobalAlignmentDeviationRate
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-! # Upper tails for fair binary words and a negative score threshold -/

namespace DomainsTest.Biology.ComputationalBiology.GlobalAlignmentDeviationRate

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared (IIDLetters)
open WantedExt.Biology.ComputationalBiology.AlignmentScorePhaseTransitionWanted
open scoped ENNReal

-- On two one-letter words the only alignments are the empty one and the single pair.
-- With both penalties one, the empty alignment is always inferior to the pair.
private lemma single (x y : Bool) : optScore 1 1 [x] [y] = if x = y then 1 else -1 := by
  classical
  let d : Finset (ℕ × ℕ) := {(0, 0)}
  have ok : IsAlignment [x].length [y].length d := by simp [IsAlignment, d]
  have value : alignScore 1 1 [x] [y] d = if x = y then 1 else -1 := by
    by_cases e : x = y <;> simp [alignScore, d, filter_singleton, e]
  have le : ∀ z ∈ alignScore 1 1 [x] [y] '' {A | IsAlignment [x].length [y].length A},
      z ≤ if x = y then 1 else -1 := by
    rintro _ ⟨A, hA, rfl⟩
    have sub : A ⊆ d := by
      rintro ⟨i,j⟩ h
      obtain ⟨hi,hj⟩ := hA.1 (i,j) h; simp at hi hj
      simp [d, hi, hj]
    by_cases empty : A = ∅
    · subst A; by_cases e : x = y <;> norm_num [alignScore, e]
    · have ed : A = d := by
        apply Finset.Subset.antisymm sub
        obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
        have only : u = (0,0) := mem_singleton.mp (sub hu)
        simpa [d, only] using hu
      rw [ed, value]
  exact le_antisymm (csSup_le ⟨_, Set.mem_image_of_mem _ ok⟩ le)
    (value ▸ le_csSup ⟨_, le⟩ (Set.mem_image_of_mem _ ok))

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

-- At the endpoint q=1, the two equal-letter outcomes each have probability 1/4.
private lemma one_tail : law.real {ω | 1 ≤ globalScore 1 1 Z 1 ω} = (1 : ℝ) / 2 := by
  let X := Z (.inl 1); let Y := Z (.inr 1)
  let E (b : Bool) := X ⁻¹' {b} ∩ Y ⁻¹' {b}
  have ind : IndepFun X Y law := iid.indep.indepFun (i := Sum.inl 0) (j := Sum.inr 0) (by decide)
  have marg (i : Index) (b : Bool) : law (Z i ⁻¹' {b}) = 1 / 2 := by
    rw [show law (Z i ⁻¹' {b}) = coin {b} from
      (measurePreserving_eval_infinitePi (fun _ : Index => coin) i).measure_preimage
        (measurableSet_singleton _).nullMeasurableSet]; cases b <;> norm_num [coin]
  have both (b : Bool) : law.real (E b) = 1 / 4 := by
    dsimp only [measureReal_def, E]
    rw [ind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
      (measurableSet_singleton _), marg, marg]; norm_num
  have union : {ω | 1 ≤ globalScore 1 1 Z 1 ω} = E false ∪ E true := by
    ext ω
    change (1 ≤ globalScore 1 1 Z 1 ω) ↔ (X ω = false ∧ Y ω = false) ∨ (X ω = true ∧ Y ω = true)
    simp only [globalScore, window, List.range_one, List.map_cons, List.map_nil,
      Nat.zero_add, Nat.add_zero, single]
    change (1 ≤ if X ω = Y ω then (1 : ℝ) else -1) ↔ _
    cases X ω <;> cases Y ω <;> norm_num
  have dis : Disjoint (E false) (E true) :=
    disjoint_left.mpr fun _ a b => Bool.noConfusion (a.1.symm.trans b.1)
  have mx : Measurable X := measurable_pi_apply _
  have my : Measurable Y := measurable_pi_apply _
  rw [union, measureReal_union dis ((mx (measurableSet_singleton _)).inter
    (my (measurableSet_singleton _))), both, both]; norm_num

-- Two independently successful one-letter blocks give a lower bound at length two;
-- this does not assume that optimal alignment scores themselves are additive.
example : (1 : ℝ) / 4 ≤ law.real {ω | 2 ≤ globalScore 1 1 Z 2 ω} := by
  have h := globalScore_tail_mul_le law Z iid 1 1 zero_le_one zero_le_one 1 1 1
  norm_num [one_tail] at h ⊢
  exact h

-- Above the growth constant the theorem applies even to a strictly negative threshold.
example {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P]
    (L : ℕ ⊕ ℕ → Ω → α) (hL : IIDLetters P L) (h : growthConst P 2 2 L < -(1/2)) :
    Tendsto (fun k : ℕ => -Real.log (P.real {ω | -(1/2 : ℝ) * (k+1) ≤ globalScore 2 2 L (k+1) ω}) /
      (k+1)) atTop (𝓝 (rate P 2 2 L (-(1/2)))) ∧ 0 < rate P 2 2 L (-(1/2)) :=
  rate_pos P L hL 2 2 (by norm_num) (by norm_num) _ (by norm_num) h

end DomainsTest.Biology.ComputationalBiology.GlobalAlignmentDeviationRate
