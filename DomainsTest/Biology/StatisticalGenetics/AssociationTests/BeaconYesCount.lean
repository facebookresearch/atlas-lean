/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.BeaconYesCount
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for the beacon likelihood-ratio count test

Independent Bernoulli coordinates give null no probability `1/2` and alternative no
probability `1/4`. The examples exercise the likelihood identities, the negative slope
and reversed threshold, binomial mass, distribution convergence, exact quantile minimality,
standardized quantile convergence, asymptotic rejection level, and the normal quantile bound.

Sources: M. M. A. Aziz, R. Ghasemi, M. Waliullah and N. Mohammed, "Aftermath of Bustamante attack
on genomic beacon service", BMC Medical Genomics 10 (Suppl. 2) (2017), Eqs. (1)–(4) and (6),
https://doi.org/10.1186/s12920-017-0278-x; S. S. Shringarpure and C. D. Bustamante,
"Privacy risks from genomic data-sharing beacons", American Journal of Human Genetics 97
(2015), Material and Methods and Appendix A, https://doi.org/10.1016/j.ajhg.2015.09.010.
-/

open MeasureTheory ProbabilityTheory Filter
open Domains.Biology.StatisticalGenetics.BeaconYesCount
open scoped unitInterval Topology

namespace DomainsTest.Biology.StatisticalGenetics.AssociationTests.BeaconYesCount

local notation "answers" => (fun i (ω : ℕ → Bool) => (Bool.toNat (ω i) : ℝ))
local notation "nullLaw" => Measure.infinitePi (fun _ : ℕ =>
  bernoulliMeasure true false (⟨1 / 2, by norm_num, by norm_num⟩ : I))
local notation "alternativeLaw" => Measure.infinitePi (fun _ : ℕ =>
  bernoulliMeasure true false (⟨3 / 4, by norm_num, by norm_num⟩ : I))

private lemma coordinate_no (p : I) (i : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p)).real
      {ω | answers i ω = 0} = 1 - p := by
  have hset : {ω : ℕ → Bool | answers i ω = 0} = (fun ω => ω i) ⁻¹' {false} := by
    ext ω
    cases h : ω i <;> simp [h]
  rw [hset, ← map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton false),
    Measure.infinitePi_map_eval]
  simp

private lemma measurable_answers (i : ℕ) : Measurable (answers i) :=
  (measurable_of_countable (fun b : Bool => (Bool.toNat b : ℝ))).comp (measurable_pi_apply i)

private lemma binary_answers (i : ℕ) (ω : ℕ → Bool) :
    answers i ω = 0 ∨ answers i ω = 1 := by
  cases h : ω i <;> simp [h]

private lemma independent_answers (p : I) :
    iIndepFun answers (Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p)) :=
  iIndepFun_infinitePi (fun _ => measurable_of_countable (fun b : Bool => (Bool.toNat b : ℝ)))

private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def threeQuarters : I := ⟨3 / 4, by norm_num, by norm_num⟩

private lemma null_no (i : ℕ) : (nullLaw).real {ω | answers i ω = 0} = 1 / 2 := by
  have h := coordinate_no half i
  norm_num [half] at h ⊢
  exact h

private lemma alternative_no (i : ℕ) :
    (alternativeLaw).real {ω | answers i ω = 0} = 1 / 2 * (1 / 2) := by
  have h := coordinate_no threeQuarters i
  norm_num [threeQuarters] at h ⊢
  exact h

local notation "concrete" => likelihoodRatioTest_reduces_to_yes_count nullLaw alternativeLaw
  answers measurable_answers binary_answers (fun _ => 1 / 2) 1 (1 / 2)
  (independent_answers half) null_no (independent_answers threeQuarters) alternative_no
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : Real.log (1 / 3 : ℝ) < 0 := by
  have h := (concrete.2.1 (by norm_num)).1
  norm_num at h
  exact h

example :
    Real.log ((nullLaw).real {ω | ∀ i < 3, answers i ω = if i = 1 then 0 else 1} /
      (alternativeLaw).real {ω | ∀ i < 3, answers i ω = if i = 1 then 0 else 1}) =
      2 * Real.log (2 / 3) + Real.log 2 ∧
    Real.log ((nullLaw).real {ω | ∀ i < 3, answers i ω = if i = 1 then 0 else 1} /
      (alternativeLaw).real {ω | ∀ i < 3, answers i ω = if i = 1 then 0 else 1}) =
      3 * Real.log 2 + Real.log (1 / 3) * 2 := by
  have h := concrete.1 3 (fun i => if i = 1 then 0 else 1)
    (fun i _ => by split <;> simp)
  norm_num [Finset.sum_range_succ] at h ⊢
  constructor
  · nlinarith [h.1]
  · exact h.2

example (x : ℕ → ℝ) (hx : ∀ i < 3, x i = 0 ∨ x i = 1) (t : ℝ) :
    Real.log ((nullLaw).real {ω | ∀ i < 3, answers i ω = x i} /
      (alternativeLaw).real {ω | ∀ i < 3, answers i ω = x i}) < t ↔
      (t - 3 * Real.log 2) / Real.log (1 / 3) < ∑ i ∈ Finset.range 3, x i := by
  have h := (concrete.2.1 (by norm_num)).2 3 x t hx
  norm_num at h
  exact h

example : (nullLaw).real {ω | ∑ i ∈ Finset.range 2, answers i ω = 1} = 1 / 2 := by
  have h := concrete.2.2.1 2 1
  norm_num at h
  exact h

example : TendstoInDistribution
    (fun n ω => deMoivreLaplaceStandardized answers (1 - 1 / 2) n ω)
    atTop (id : ℝ → ℝ) (fun _ => nullLaw) (gaussianReal 0 1) :=
  concrete.2.2.2.1

example (n : ℕ) :
    let t' := cdfQuantile ((nullLaw).map fun ω => ∑ i ∈ Finset.range n, answers i ω)
      (1 - 1 / 20)
    (nullLaw).real {ω | t' < ∑ i ∈ Finset.range n, answers i ω} ≤ 1 / 20 ∧
      ∀ t < t', 1 / 20 < (nullLaw).real {ω | t < ∑ i ∈ Finset.range n, answers i ω} :=
  (concrete.2.2.2.2.1 (1 / 20) (by norm_num) (by norm_num)).1 n

example : Tendsto (fun n : ℕ =>
    (cdfQuantile ((nullLaw).map fun ω => ∑ i ∈ Finset.range n, answers i ω) (1 - 1 / 20) -
      n * (1 - 1 / 2)) / Real.sqrt (n * (1 / 2) * (1 - 1 / 2))) atTop
    (𝓝 (cdfQuantile (gaussianReal 0 1) (1 - 1 / 20))) :=
  (concrete.2.2.2.2.1 (1 / 20) (by norm_num) (by norm_num)).2.1

example : Tendsto (fun n : ℕ => (nullLaw).real {ω | n * (1 - 1 / 2) +
    cdfQuantile (gaussianReal 0 1) (1 - 1 / 20) * Real.sqrt (n * (1 / 2) * (1 - 1 / 2)) <
      ∑ i ∈ Finset.range n, answers i ω}) atTop (𝓝 (1 / 20)) :=
  (concrete.2.2.2.2.1 (1 / 20) (by norm_num) (by norm_num)).2.2

example : (1.64 : ℝ) < cdfQuantile (gaussianReal 0 1) 0.95 ∧
    cdfQuantile (gaussianReal 0 1) 0.95 < 1.65 :=
  concrete.2.2.2.2.2

end DomainsTest.Biology.StatisticalGenetics.AssociationTests.BeaconYesCount
