/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.SingleClassHBD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of the single-class HBD model

A rate of two, mixing coefficient one quarter, two positive unit gaps, and allele
frequencies one quarter and three quarters distinguish both states and both
homozygotes. The tests cover heterozygotes, marker laws, the forward likelihood,
positive segment counts, and elementary and maximal tract lengths.
-/

namespace DomainsTest.Biology.SingleClassHBD

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.SingleClassHBDWanted
open scoped ENNReal BigOperators

private noncomputable def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩

private noncomputable def alleles : ℕ → PMF Bool := fun _ =>
  PMF.ofFintype (fun a => ENNReal.ofReal (if a then (1 / 4 : ℝ) else 3 / 4)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by cases a <;> norm_num)]
    norm_num)

private theorem transitions :
    transition 2 quarter 1 true true = Real.exp (-2) + (1 - Real.exp (-2)) / 4 ∧
    transition 2 quarter 1 false true = (1 - Real.exp (-2)) / 4 ∧
    transition 2 quarter 1 false false = Real.exp (-2) + 3 * (1 - Real.exp (-2)) / 4 ∧
    transition 2 quarter 1 true false = 3 * (1 - Real.exp (-2)) / 4 := by
  have h := (singleClassHBD_specification Bool 2 (fun _ => 1) (by norm_num)
    2 (by norm_num) quarter (by norm_num [quarter]) (by norm_num [quarter]) alleles).1 1
      (by norm_num)
  have hc := And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.1))
  norm_num [quarter, div_eq_mul_inv] at hc ⊢
  refine ⟨hc.1, hc.2.1, ?_, ?_⟩
  · rw [hc.2.2.1]
    ring
  · rw [hc.2.2.2]
    ring

private theorem transition_invariants :
    (∀ s t : Bool, 0 ≤ transition 2 quarter 1 s t) ∧
    (∀ s : Bool, ∑ t : Bool, transition 2 quarter 1 s t = 1) ∧
    (∀ t : Bool, ∑ s : Bool, stateMass quarter s * transition 2 quarter 1 s t =
      stateMass quarter t) ∧ (expMeasure 2 (Set.Ioi 1)).toReal = Real.exp (-2) := by
  have h := (singleClassHBD_specification Bool 2 (fun _ => 1) (by norm_num)
    2 (by norm_num) quarter (by norm_num [quarter]) (by norm_num [quarter]) alleles).1 1
      (by norm_num)
  simpa only [mul_one] using h.2.2.2.2

private theorem positive_redraw :
    0 < transition 2 quarter 1 false true ∧ 0 < transition 2 quarter 1 true false := by
  have he : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [transitions.2.1, transitions.2.2.2]
  exact ⟨div_pos (sub_pos.mpr he) (by norm_num),
    div_pos (mul_pos (by norm_num) (sub_pos.mpr he)) (by norm_num)⟩

private theorem homozygotes (m : ℕ) (a : Bool) :
    (emission (alleles m) true (Sym2.mk a a)).toReal = (if a then 1 / 4 else 3 / 4) ∧
    (emission (alleles m) false (Sym2.mk a a)).toReal = (if a then 1 / 16 else 9 / 16) := by
  have h := (singleClassHBD_specification Bool 2 (fun _ => 1) (by norm_num)
    2 (by norm_num) quarter (by norm_num [quarter]) (by norm_num [quarter]) alleles).2.1 m a a
  cases a <;> norm_num [alleles, PMF.ofFintype_apply] at h ⊢ <;> exact h

private theorem heterozygotes (m : ℕ) :
    (emission (alleles m) true (Sym2.mk true false)).toReal = 0 ∧
    (emission (alleles m) true (Sym2.mk false true)).toReal = 0 ∧
    (emission (alleles m) false (Sym2.mk true false)).toReal = 3 / 8 ∧
    (emission (alleles m) false (Sym2.mk false true)).toReal = 3 / 8 := by
  have h := (singleClassHBD_specification Bool 2 (fun _ => 1) (by norm_num)
    2 (by norm_num) quarter (by norm_num [quarter]) (by norm_num [quarter]) alleles).2.1
  have h₁ := h m true false
  have h₂ := h m false true
  norm_num [alleles, PMF.ofFintype_apply] at h₁ h₂
  exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩

private theorem marker_and_observation_laws :
    ∃ Q : PMF (Fin 3 → Bool),
      (∀ s, (Q s).toReal = pathMass 2 (fun _ => 1) 2 quarter s) ∧
      (∀ m : Fin 3, ((Q.map (fun s => s m)) true).toReal = 1 / 4 ∧
        ((Q.map (fun s => s m)) false).toReal = 3 / 4) ∧
      ((∑ s, (Q s).toReal * ∑ m : Fin 3, (1 / 3 : ℝ) * (if s m then 1 else 0)) =
        1 / 4) ∧
      (∃ O : PMF (Fin 3 → Sym2 Bool), ∀ g : ℕ → Sym2 Bool,
        (O (fun m => g m)).toReal =
          ∑ s, (Q s).toReal * ∏ m : Fin 3, (emission (alleles m) (s m) (g m)).toReal) ∧
      (∀ g : ℕ → Sym2 Bool, likelihood 2 (fun _ => 1) 2 quarter alleles g =
        ∑ s, (Q s).toReal * ∏ m : Fin 3, (emission (alleles m) (s m) (g m)).toReal) := by
  obtain ⟨Q, hQ, hm, hw, hO, hL⟩ := (singleClassHBD_specification Bool 2 (fun _ => 1)
    (by norm_num) 2 (by norm_num) quarter (by norm_num [quarter]) (by norm_num [quarter])
    alleles).2.2.1
  refine ⟨Q, hQ, ?_, ?_, hO, hL⟩
  · intro m
    constructor
    · simpa [stateMass, quarter] using hm m true
    · calc
        _ = stateMass quarter false := hm m false
        _ = 3 / 4 := by norm_num [stateMass, quarter]
  · simpa [quarter] using hw (fun _ => (1 / 3 : ℝ)) (by norm_num)
      (by norm_num [Fin.sum_univ_succ])

private def mixed (m : ℕ) : Sym2 Bool :=
  if m = 1 then Sym2.mk true false else Sym2.mk true true

private theorem mixed_likelihood :
    likelihood 2 (fun _ => 1) 2 quarter alleles mixed =
      9 * (7 - 3 * Real.exp (-2)) ^ 2 / 131072 := by
  have eh : ∀ m, (emission (alleles m) true (Sym2.mk true true)).toReal = 1 / 4 :=
    fun m => (homozygotes m true).1
  have en : ∀ m, (emission (alleles m) false (Sym2.mk true true)).toReal = 1 / 16 :=
    fun m => (homozygotes m true).2
  have hh : ∀ m, (emission (alleles m) true (Sym2.mk true false)).toReal = 0 :=
    fun m => (heterozygotes m).1
  have hn : ∀ m, (emission (alleles m) false (Sym2.mk true false)).toReal = 3 / 8 :=
    fun m => (heterozygotes m).2.2.1
  simp [likelihood, forward, mixed, eh, en, hh, hn, transition, stateMass, quarter]
  ring

private theorem mixed_observation :
    ∃ O : PMF (Fin 3 → Sym2 Bool),
      (O (fun m => mixed m)).toReal = 9 * (7 - 3 * Real.exp (-2)) ^ 2 / 131072 := by
  obtain ⟨Q, _, _, _, ⟨O, hO⟩, hL⟩ := (singleClassHBD_specification Bool 2 (fun _ => 1)
    (by norm_num) 2 (by norm_num) quarter (by norm_num [quarter]) (by norm_num [quarter])
    alleles).2.2.1
  refine ⟨O, ?_⟩
  rw [hO, ← hL, mixed_likelihood]

private theorem elementary_lengths :
    IsProbabilityMeasure (expMeasure 2) ∧
      Integrable (fun x : ℝ => x) (expMeasure 2) ∧ (∫ x : ℝ, x ∂expMeasure 2) = 1 / 2 :=
  (singleClassHBD_specification Bool 2 (fun _ => 1) (by norm_num) 2 (by norm_num)
    quarter (by norm_num [quarter]) (by norm_num [quarter]) alleles).2.2.2.1

private theorem segment_counts :
    IsProbabilityMeasure (segmentCount quarter) ∧
      (∀ k : ℕ, segmentCount quarter {k + 1} = ENNReal.ofReal ((1 / 4) ^ k * (3 / 4))) ∧
      segmentCount quarter {0} = 0 ∧ segmentCount quarter {1} = ENNReal.ofReal (3 / 4) ∧
      segmentCount quarter {2} = ENNReal.ofReal (3 / 16) := by
  have h := (singleClassHBD_specification Bool 2 (fun _ => 1) (by norm_num) 2
    (by norm_num) quarter (by norm_num [quarter]) (by norm_num [quarter]) alleles).2.2.2.2.1
  refine ⟨h.1, ?_, h.2.1, ?_, ?_⟩
  · intro k
    have hk := h.2.2 k
    norm_num [quarter] at hk ⊢
    exact hk
  · trans ENNReal.ofReal ((quarter : ℝ) ^ 0 * (1 - (quarter : ℝ)))
    · exact h.2.2 0
    · congr 1
      norm_num [quarter]
  · trans ENNReal.ofReal ((quarter : ℝ) ^ 1 * (1 - (quarter : ℝ)))
    · exact h.2.2 1
    · congr 1
      norm_num [quarter]

private theorem tract_lengths :
    tractLaw 2 quarter = expMeasure (3 / 2) ∧
      IsProbabilityMeasure (tractLaw 2 quarter) ∧
      Integrable (fun x : ℝ => x) (tractLaw 2 quarter) ∧
      (∫ x : ℝ, x ∂tractLaw 2 quarter) = 2 / 3 := by
  have h := (singleClassHBD_specification Bool 2 (fun _ => 1) (by norm_num) 2
    (by norm_num) quarter (by norm_num [quarter]) (by norm_num [quarter]) alleles).2.2.2.2.2
  norm_num [quarter] at h
  exact h

end DomainsTest.Biology.SingleClassHBD
