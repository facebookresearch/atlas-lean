/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.PreDetectionReproduction

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for pre-detection reproduction and forward tracing

`DomainsTest.Biology.Epidemiology.PreDetectionReproduction.numerical_scenarios` derives
numerical corollaries for measurable detection age one almost surely, rate three, and the
infectious interval from one quarter to five quarters. On any probability space with mutually
independent measurable Boolean marks of probability `p`, a representative mark independent of
detection, and measurable quarantine ages bounded by the latent age on marked contacts almost
surely, it checks both sides of the equality threshold, residual isolation, marked-contact removal,
and complete isolation.

`DomainsTest.Biology.Epidemiology.PreDetectionReproduction.equality_case` checks pre-detection
reproduction equal to one. `DomainsTest.Biology.Epidemiology.PreDetectionReproduction.full_residual`
checks that residual fraction one prevents control even when every contact is traced.

Source: D. Klinkenberg, C. Fraser and H. Heesterbeek, “The effectiveness of contact tracing in
emerging epidemics”, PLoS ONE 1 (2006), e12, Introduction, The Model, and Single-step tracing
without delays, https://doi.org/10.1371/journal.pone.0000012.
-/

namespace DomainsTest.Biology.Epidemiology.PreDetectionReproduction

open MeasureTheory ProbabilityTheory Set
open WantedExt.Biology.PreDetectionReproductionWanted

private theorem numerical_scenarios
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → ℝ) (hD : Measurable D) (hD1 : ∀ᵐ ω ∂μ, D ω = 1)
    (C : ℝ → ℕ → Ω → Bool)
    (hC : ∀ p ∈ Icc (0 : ℝ) 1, ∀ i, Measurable (C p i))
    (hTrace : ∀ p ∈ Icc (0 : ℝ) 1, ∀ i,
      μ {ω | C p i ω = true} = ENNReal.ofReal p)
    (hContacts : ∀ p ∈ Icc (0 : ℝ) 1, iIndepFun (C p) μ)
    (hIndependent : ∀ p ∈ Icc (0 : ℝ) 1, IndepFun (C p 0) D μ)
    (Q : ℝ → Ω → ℝ) (hQ : ∀ p ∈ Icc (0 : ℝ) 1, Measurable (Q p))
    (hIdeal : ∀ p ∈ Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, C p 0 ω = true → Q p ω ≤ 1 / 4) :
    let Rpre := fun p : ℝ =>
      ∫ ω, quarantinedOffspring 3 (1 / 4) (5 / 4) (D ω) (C p 0 ω) (Q p ω) ∂μ
    let Rq := fun p k : ℝ => ∫ ω,
      quarantinedOffspring 3 (1 / 4) (5 / 4) (D ω) (C p 0 ω) (Q p ω) +
        k * (3 - quarantinedOffspring 3 (1 / 4) (5 / 4) (D ω) (C p 0 ω) (Q p ω)) ∂μ
    (∫ ω, preDetectionOffspring 3 (1 / 4) (5 / 4) (D ω) +
      (1 / 4) * (3 - preDetectionOffspring 3 (1 / 4) (5 / 4) (D ω)) ∂μ) = 39 / 16 ∧
    Rpre (1 / 3) = 3 / 2 ∧ Rpre (5 / 9) = 1 ∧ Rpre (2 / 3) = 3 / 4 ∧
    IsLeast {p : ℝ | p ∈ Icc 0 1 ∧ Rpre p = 1} (5 / 9) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, Rq p 0 < 1 ↔ 5 / 9 < p) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, Rq p (1 / 4) < 1 ↔ 23 / 27 < p) ∧
    Rq (5 / 6) (1 / 4) = 33 / 32 ∧ Rq (23 / 27) (1 / 4) = 1 ∧
    Rq (8 / 9) (1 / 4) = 15 / 16 ∧
    (∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ Rpre p ∧ Rpre p ≤ 9 / 4 ∧
      Rq p (1 / 4) = Rpre p + (1 / 4) * (3 - Rpre p) ∧
      Rq p (1 / 4) = (3 / 4) * Rpre p + 3 / 4) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, C p 0 ω = true →
      quarantinedOffspring 3 (1 / 4) (5 / 4) (D ω) (C p 0 ω) (Q p ω) = 0) := by
  have hbase : (∫ ω, preDetectionOffspring 3 (1 / 4) (5 / 4) (D ω) ∂μ) = 9 / 4 := by
    calc
      _ = ∫ _ : Ω, (9 / 4 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hD1] with ω hω
        norm_num [preDetectionOffspring, hω]
      _ = 9 / 4 := by simp
  have h := preDetectionReproduction_forwardTracing μ 3 (1 / 4) (5 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Icc]) D hD
    (Or.inr hD1) C hC hTrace hContacts hIndependent Q hQ
  dsimp only at h ⊢
  norm_num only at h
  rw [hbase] at h
  obtain ⟨huntraced, hbounds, hideal⟩ := h
  obtain ⟨hzero, hformula, hthreshold⟩ := hideal hIdeal
  have ht := hthreshold (by norm_num)
  norm_num at ht
  have h13 := hformula (1 / 3) (by norm_num [Icc])
  have h59 := hformula (5 / 9) (by norm_num [Icc])
  have h23 := hformula (2 / 3) (by norm_num [Icc])
  have h56 := (hbounds (5 / 6) (by norm_num [Icc])).2.2.1
  have hcrit := (hbounds (23 / 27) (by norm_num [Icc])).2.2.1
  have h89 := (hbounds (8 / 9) (by norm_num [Icc])).2.2.1
  rw [hformula _ (by norm_num [Icc])] at h56 hcrit h89
  norm_num at huntraced h13 h59 h23 h56 hcrit h89
  refine ⟨huntraced, h13, h59, h23, ht.1, ?_, ?_, h56, hcrit, h89, ?_, hzero⟩
  · intro p hp
    exact ((hbounds p hp).2.2.2.2.2).trans (ht.2 p hp.1 hp.2)
  · intro p hp
    have he := (hbounds p hp).2.2.2.2.1 (by norm_num)
    rw [hformula p hp] at he
    norm_num at he
    exact he.trans (by constructor <;> intro hh <;> linarith)
  · intro p hp
    have hb := hbounds p hp
    refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
    convert hb.2.2.2.1 using 1

private theorem equality_case
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → ℝ) (hD : Measurable D) (hD1 : ∀ᵐ ω ∂μ, D ω = 1)
    (C : ℝ → ℕ → Ω → Bool)
    (hC : ∀ p ∈ Icc (0 : ℝ) 1, ∀ i, Measurable (C p i))
    (hTrace : ∀ p ∈ Icc (0 : ℝ) 1, ∀ i,
      μ {ω | C p i ω = true} = ENNReal.ofReal p)
    (hContacts : ∀ p ∈ Icc (0 : ℝ) 1, iIndepFun (C p) μ)
    (hIndependent : ∀ p ∈ Icc (0 : ℝ) 1, IndepFun (C p 0) D μ)
    (Q : ℝ → Ω → ℝ) (hQ : ∀ p ∈ Icc (0 : ℝ) 1, Measurable (Q p))
    (hIdeal : ∀ p ∈ Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, C p 0 ω = true → Q p ω ≤ 1 / 4) :
    let Rpre := fun p : ℝ =>
      ∫ ω, quarantinedOffspring (4 / 3) (1 / 4) (5 / 4) (D ω) (C p 0 ω) (Q p ω) ∂μ
    IsLeast {p : ℝ | p ∈ Icc 0 1 ∧ Rpre p = 1} 0 ∧
    Rpre 0 = 1 ∧ Rpre (1 / 2) = 1 / 2 ∧
    ∀ p ∈ Icc (0 : ℝ) 1, Rpre p < 1 ↔ 0 < p := by
  have hbase : (∫ ω, preDetectionOffspring (4 / 3) (1 / 4) (5 / 4) (D ω) ∂μ) = 1 := by
    calc
      _ = ∫ _ : Ω, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hD1] with ω hω
        norm_num [preDetectionOffspring, hω]
      _ = 1 := by simp
  have h := preDetectionReproduction_forwardTracing μ (4 / 3) (1 / 4) (5 / 4) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Icc]) D hD
    (Or.inr hD1) C hC hTrace hContacts hIndependent Q hQ
  dsimp only at h ⊢
  rw [hbase] at h
  have hi := h.2.2 hIdeal
  have ht := hi.2.2 (by norm_num)
  have h0 := hi.2.1 0 (by norm_num [Icc])
  have hhalf := hi.2.1 (1 / 2) (by norm_num [Icc])
  norm_num at ht h0 hhalf
  exact ⟨ht.1, h0, hhalf, fun p hp => ht.2 p hp.1 hp.2⟩

private theorem full_residual
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → ℝ) (hD : Measurable D) (hD1 : ∀ᵐ ω ∂μ, D ω = 1)
    (C : ℝ → ℕ → Ω → Bool)
    (hC : ∀ p ∈ Icc (0 : ℝ) 1, ∀ i, Measurable (C p i))
    (hTrace : ∀ p ∈ Icc (0 : ℝ) 1, ∀ i,
      μ {ω | C p i ω = true} = ENNReal.ofReal p)
    (hContacts : ∀ p ∈ Icc (0 : ℝ) 1, iIndepFun (C p) μ)
    (hIndependent : ∀ p ∈ Icc (0 : ℝ) 1, IndepFun (C p 0) D μ)
    (Q : ℝ → Ω → ℝ) (hQ : ∀ p ∈ Icc (0 : ℝ) 1, Measurable (Q p)) :
    let Rq := fun p : ℝ => ∫ ω,
      quarantinedOffspring 3 (1 / 4) (5 / 4) (D ω) (C p 0 ω) (Q p ω) +
        (3 - quarantinedOffspring 3 (1 / 4) (5 / 4) (D ω) (C p 0 ω) (Q p ω)) ∂μ
    Rq 1 = 3 ∧ ¬ Rq 1 < 1 := by
  have h := preDetectionReproduction_forwardTracing μ 3 (1 / 4) (5 / 4) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Icc]) D hD
    (Or.inr hD1) C hC hTrace hContacts hIndependent Q hQ
  have h1 := (h.2.1 1 (by norm_num [Icc])).2.2.2.1
  dsimp only at h1 ⊢
  have hvalue : (3 : ℝ) * (5 / 4 - 1 / 4) = 3 := by norm_num
  have htotal : (∫ ω, quarantinedOffspring 3 (1 / 4) (5 / 4) (D ω) (C 1 0 ω) (Q 1 ω) +
      (3 - quarantinedOffspring 3 (1 / 4) (5 / 4) (D ω) (C 1 0 ω) (Q 1 ω)) ∂μ) = 3 := by
    simpa only [sub_self, zero_mul, zero_add, one_mul, hvalue] using h1
  exact ⟨htotal, by rw [htotal]; norm_num⟩

end DomainsTest.Biology.Epidemiology.PreDetectionReproduction
