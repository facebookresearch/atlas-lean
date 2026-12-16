/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.HeterochronousLambdaLikelihood

/-!
# Tests for the heterochronous Λ-coalescent likelihood

The hypotheses hold for a constant effective population size (non-vacuity), with which the
theorem applies to two samples under Kingman's coalescent (`Λ = δ₀`): the likelihood of their
merger at time `t > 0` is `exp (-t)`, the likelihood of no merger is `0`, and the block-size
probability is `1`. A heterochronous design with one sample at time `0` and one at time `1` has
likelihood `0` for a merger at `t ≤ 1` (before the second sample arrives) and `exp (-(t - 1))`
for `t > 1`. A single sample has no merger with probability one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent
open Domains.Biology.PopulationGenetics.Coalescent.HeterochronousLambda

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.HeterochronousLambdaLikelihood

/-- One sampling time, `0`. -/
def atZero : Fin 1 → ℝ := fun _ => 0

/-- Two samples at the sampling time. -/
def two : Fin 1 → ℕ := fun _ => 2

/-- One sample at the sampling time. -/
def one : Fin 1 → ℕ := fun _ => 1

/-- **Non-vacuity**: a constant effective population size satisfies the hypotheses, and the
theorem gives the density of the block sizes and times of two samples under Kingman's
coalescent. -/
theorem pair_density (K : ℕ) (m : Fin K → ℕ) {B : Set (Fin K → ℝ)} (hB : MeasurableSet B) :
    HazardProcess.inputMeasure (sizeEventSet atZero two (Measure.dirac 0) (fun _ => 1) K m B) =
      ∫⁻ t in B, likelihood atZero two (Measure.dirac 0) (fun _ => 1) m t :=
  (heterochronous_lambda_likelihood atZero two (fun _ => le_rfl) (Measure.dirac 0) (fun _ => 1)
    measurable_const (fun _ _ => one_pos) (fun _ _ => by simp)).2.1 K m B hB

lemma sampledBefore_atZero (c : Fin 1 → ℕ) (u : ℝ) :
    sampledBefore atZero c u = if 0 < u then c 0 else 0 := by
  unfold sampledBefore atZero
  rw [Fin.sum_univ_one]

/-- **Kingman's coalescent of two samples**: the likelihood of their merger at time `t > 0` is
`exp (-t)`, the exponential density of rate `C(2, 2) = 1`. -/
theorem likelihood_pair {t : ℝ} (ht : 0 < t) :
    likelihood atZero two (Measure.dirac 0) (fun _ => 1) (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) =
      ENNReal.ofReal (Real.exp (-t)) := by
  have hcond : (∀ k : Fin 1, 0 < (fun _ => t) k) ∧ StrictMono (fun _ : Fin 1 => t) :=
    ⟨fun _ => ht, fun a b hab => absurd hab (by simp [Subsingleton.elim a b])⟩
  have hA : ∀ u : ℝ, lineageCount atZero two (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) u =
      if 0 < u then (if t < u then 1 else 2) else 0 := by
    intro u
    simp only [lineageCount, sampledBefore_atZero, two, Finset.univ_unique,
      Finset.sum_singleton]
    split_ifs <;> omega
  have hint : ∫⁻ u in Ioi 0, ENNReal.ofReal (totalMergerRate (Measure.dirac 0)
      (lineageCount atZero two (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) u) / 1) =
        ENNReal.ofReal t := by
    rw [← Ioc_union_Ioi_eq_Ioi ht.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have h1 : ∫⁻ u in Ioc 0 t, ENNReal.ofReal (totalMergerRate (Measure.dirac 0)
        (lineageCount atZero two (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) u) / 1) =
          ∫⁻ _ in Ioc 0 t, 1 :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu => by
        rw [hA u, ite_eq_left hu.1, ite_eq_right (not_lt.2 hu.2), totalMergerRate_dirac_zero]
        norm_num
    have h2 : ∫⁻ u in Ioi t, ENNReal.ofReal (totalMergerRate (Measure.dirac 0)
        (lineageCount atZero two (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) u) / 1) =
          ∫⁻ _ in Ioi t, 0 :=
      setLIntegral_congr_fun measurableSet_Ioi fun u hu => by
        rw [hA u, ite_eq_left (ht.trans hu), ite_eq_left (show t < u from hu),
          totalMergerRate_dirac_zero]
        norm_num
    rw [h1, h2, lintegral_zero, add_zero, setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
  have hAt : lineageCount atZero two (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) t = 2 := by
    rw [hA, ite_eq_left ht, ite_eq_right (lt_irrefl t)]
  unfold likelihood
  rw [ite_eq_left hcond, hint, Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _)
    (fun b _ hb => absurd (Subsingleton.elim b 0) hb), hAt, mergerRate_dirac_zero]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ht.le, ← EReal.coe_neg, EReal.exp_coe]
  norm_num

/-- With two samples, the likelihood of no merger at all is `0`: the total rate stays `1`
forever, so the two lineages merge almost surely. -/
theorem likelihood_pair_no_merger (t : Fin 0 → ℝ) :
    likelihood atZero two (Measure.dirac 0) (fun _ => 1) (fun _ => 0) t = 0 := by
  have hint : ∫⁻ u in Ioi 0, ENNReal.ofReal
      (totalMergerRate (Measure.dirac 0) (lineageCount atZero two (fun _ => 0) t u) / 1) = ⊤ := by
    have : ∀ u ∈ Ioi (0 : ℝ), ENNReal.ofReal (totalMergerRate (Measure.dirac 0)
        (lineageCount atZero two (fun _ => 0) t u) / 1) = 1 := fun u hu => by
      simp [lineageCount, sampledBefore_atZero, two, show (0 : ℝ) < u from hu,
        totalMergerRate_dirac_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi this, setLIntegral_const, one_mul,
      Real.volume_Ioi]
  unfold likelihood
  rw [hint]
  simp

/-- A single sample never merges: the likelihood of no merger is `1`. -/
theorem likelihood_single (t : Fin 0 → ℝ) :
    likelihood atZero one (Measure.dirac 0) (fun _ => 1) (fun _ => 0) t = 1 := by
  have hint : ∫⁻ u in Ioi 0, ENNReal.ofReal
      (totalMergerRate (Measure.dirac 0) (lineageCount atZero one (fun _ => 0) t u) / 1) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_).trans lintegral_zero
    simp only [lineageCount, sampledBefore_atZero, one, totalMergerRate_dirac_zero]
    split_ifs <;> simp
  have hcond : (∀ k : Fin 0, 0 < t k) ∧ StrictMono t :=
    ⟨fun k => k.elim0, fun a _ _ => a.elim0⟩
  unfold likelihood
  rw [hint, ite_eq_left hcond]
  simp

/-- For two samples under Kingman's coalescent, the block-size probability of the merger is
`1`: only pairs merge. -/
theorem blockSizeProb_pair {t : ℝ} (ht : 0 < t) :
    blockSizeProb atZero two (Measure.dirac 0) (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) = 1 := by
  have hAt : lineageCount atZero two (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) t = 2 := by
    simp [lineageCount, sampledBefore_atZero, two, ht]
  simp [blockSizeProb, hAt, totalMergerRate_dirac_zero, mergerRate_dirac_zero]

/-- Two heterochronous sampling times: `0` and `1`. -/
def heteroTimes : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

/-- One sample at each of the two sampling times. -/
def oneEach : Fin 2 → ℕ := fun _ => 1

lemma sampledBefore_heteroTimes (u : ℝ) :
    sampledBefore heteroTimes oneEach u = (if 0 < u then 1 else 0) + (if 1 < u then 1 else 0) := by
  unfold sampledBefore heteroTimes oneEach
  rw [Fin.sum_univ_two]
  simp

/-- **Heterochronous Kingman coalescent**: with one sample at time `0` and one at time `1`, no
merger can happen at `t ≤ 1` because only one lineage is extant before time `1`. -/
theorem likelihood_heterochronous_before {t : ℝ} (ht1 : t ≤ 1) :
    likelihood heteroTimes oneEach (Measure.dirac 0) (fun _ => 1) (fun _ : Fin 1 => 2)
      (fun _ : Fin 1 => t) = 0 := by
  have hAt : lineageCount heteroTimes oneEach (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) t ≤ 1 := by
    simp only [lineageCount, sampledBefore_heteroTimes, not_lt.2 ht1, ↓reduceIte, add_zero]
    split_ifs <;> omega
  have hchoose : (lineageCount heteroTimes oneEach (fun _ : Fin 1 => 2)
      (fun _ : Fin 1 => t) t).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold likelihood
  rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _)
    (fun b _ hb => absurd (Subsingleton.elim b 0) hb), hchoose]
  simp

/-- **Heterochronous Kingman coalescent**: with one sample at time `0` and one at time `1`, the
likelihood of their merger at time `t > 1` is `exp (-(t - 1))`, since the hazard is `0` on
`(0, 1]` and `1` on `(1, t]`. -/
theorem likelihood_heterochronous_after {t : ℝ} (ht : 1 < t) :
    likelihood heteroTimes oneEach (Measure.dirac 0) (fun _ => 1) (fun _ : Fin 1 => 2)
      (fun _ : Fin 1 => t) = ENNReal.ofReal (Real.exp (-(t - 1))) := by
  have ht0 : 0 < t := by linarith
  have hcond : (∀ k : Fin 1, 0 < (fun _ => t) k) ∧ StrictMono (fun _ : Fin 1 => t) :=
    ⟨fun _ => ht0, fun a b hab => absurd hab (by simp [Subsingleton.elim a b])⟩
  have hA : ∀ u : ℝ, lineageCount heteroTimes oneEach (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) u =
      ((if 0 < u then 1 else 0) + (if 1 < u then 1 else 0)) - (if t < u then 1 else 0) := by
    intro u
    simp [lineageCount, sampledBefore_heteroTimes]
  have hint : ∫⁻ u in Ioi 0, ENNReal.ofReal (totalMergerRate (Measure.dirac 0)
      (lineageCount heteroTimes oneEach (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) u) / 1) =
        ENNReal.ofReal (t - 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi
      (Ioc_disjoint_Ioi le_rfl), ← Ioc_union_Ioi_eq_Ioi ht.le,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have h1 : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (totalMergerRate (Measure.dirac 0)
        (lineageCount heteroTimes oneEach (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) u) / 1) =
          ∫⁻ _ in Ioc (0 : ℝ) 1, 0 :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu => by
        have hlt : ¬ t < u := not_lt.2 (hu.2.trans ht.le)
        rw [hA u, ite_eq_left hu.1, ite_eq_right (not_lt.2 hu.2), ite_eq_right hlt,
          totalMergerRate_dirac_zero]
        norm_num
    have h2 : ∫⁻ u in Ioc 1 t, ENNReal.ofReal (totalMergerRate (Measure.dirac 0)
        (lineageCount heteroTimes oneEach (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) u) / 1) =
          ∫⁻ _ in Ioc 1 t, 1 :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu => by
        rw [hA u, ite_eq_left (zero_lt_one.trans hu.1), ite_eq_left hu.1,
          ite_eq_right (not_lt.2 hu.2), totalMergerRate_dirac_zero]
        norm_num
    have h3 : ∫⁻ u in Ioi t, ENNReal.ofReal (totalMergerRate (Measure.dirac 0)
        (lineageCount heteroTimes oneEach (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) u) / 1) =
          ∫⁻ _ in Ioi t, 0 :=
      setLIntegral_congr_fun measurableSet_Ioi fun u hu => by
        rw [hA u, ite_eq_left (ht0.trans hu), ite_eq_left (ht.trans hu),
          ite_eq_left (show t < u from hu), totalMergerRate_dirac_zero]
        norm_num
    rw [h1, h2, h3, lintegral_zero, lintegral_zero, zero_add, add_zero, setLIntegral_const,
      one_mul, Real.volume_Ioc]
  have hAt : lineageCount heteroTimes oneEach (fun _ : Fin 1 => 2) (fun _ : Fin 1 => t) t = 2 := by
    rw [hA, ite_eq_left ht0, ite_eq_left ht, ite_eq_right (lt_irrefl t)]
  unfold likelihood
  rw [ite_eq_left hcond, hint, Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _)
    (fun b _ hb => absurd (Subsingleton.elim b 0) hb), hAt, mergerRate_dirac_zero]
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith : (0 : ℝ) ≤ t - 1), ← EReal.coe_neg,
    EReal.exp_coe]
  norm_num

end DomainsTest.Biology.PopulationGenetics.Coalescent.HeterochronousLambdaLikelihood
