/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import MathlibExt.InformationTheory.ChernoffInformation
public import MathlibExt.InformationTheory.Pinsker

open Real Set Filter
open scoped Topology
open MathlibExt.InformationTheory (bernoulliKL)
open MathlibExt.InformationTheory.Pinsker (binary_pinsker_of_mem_Icc)

namespace InformationTheory

noncomputable section

private def rareRef (p t : ℝ) : ℝ := p * exp (-(t/p))

-- The rare atom contributes exactly t. The common atom contributes
-- between q-p and zero, so it costs at most p in this bracket.
private lemma rareRef_bounds {p t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    0 < rareRef p t ∧ rareRef p t ≤ p ∧
      t-p ≤ bernoulliKL p (rareRef p t) ∧ bernoulliKL p (rareRef p t) ≤ t := by
  let q := rareRef p t
  have hq : 0 < q := mul_pos hp.1 (exp_pos _)
  have hqp : q ≤ p := by
    apply mul_le_of_le_one_right hp.1.le
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht hp.1.le))
  have hc : 0 < 1-p := sub_pos.mpr hp.2
  have hd : 0 < 1-q := sub_pos.mpr (hqp.trans_lt hp.2)
  have hrare : p * log (p/q) = t := by
    have hr : p/q = (exp (-(t/p)))⁻¹ := by
      dsimp only [q, rareRef]
      field_simp [hp.1.ne', (exp_pos (-(t/p))).ne']
    rw [hr, log_inv, log_exp, neg_neg]
    field_simp [hp.1.ne']
  have hlo : q-p ≤ (1-p)*log ((1-p)/(1-q)) := by
    have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hd hc)) hc.le
    have he : (1-p)*((1-q)/(1-p)-1) = p-q := by
      field_simp [hc.ne']; ring
    rw [he, log_div hd.ne' hc.ne'] at h
    rw [log_div hc.ne' hd.ne']
    linarith only [h]
  have hhi : (1-p)*log ((1-p)/(1-q)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hc.le
    exact log_nonpos (div_nonneg hc.le hd.le)
      ((div_le_one hd).2 (by linarith only [hqp]))
  refine ⟨hq, hqp, ?_, ?_⟩ <;>
    unfold bernoulliKL <;>
    first
    | change t-p ≤ p*log (p/q) + (1-p)*log ((1-p)/(1-q))
      linarith only [hrare, hlo, hq]
    | change p*log (p/q) + (1-p)*log ((1-p)/(1-q)) ≤ t
      linarith only [hrare, hhi]

private lemma pick_reference {p t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    ∃ q : ℝ, (0 < q ∧ q ≤ p) ∧
      q ∈ Icc (rareRef p (t+p)) (rareRef p t) ∧ bernoulliKL p q = t := by
  have hL := rareRef_bounds hp (add_nonneg ht hp.1.le)
  have hR := rareRef_bounds hp ht
  have hlr : rareRef p (t+p) ≤ rareRef p t := by
    unfold rareRef
    apply mul_le_mul_of_nonneg_left _ hp.1.le
    apply exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_right (by linarith only [hp.1]) hp.1.le)
  have hcont : ContinuousOn (bernoulliKL p) (Icc (rareRef p (t+p)) (rareRef p t)) := by
    intro z hz
    have hz₀ := hL.1.trans_le hz.1
    have hz₁ : z < 1 := (hz.2.trans hR.2.1).trans_lt hp.2
    have hcommon : 0 < 1-z := sub_pos.mpr hz₁
    have hA : ContinuousAt (fun w : ℝ => p/w) z :=
      continuousAt_const.div continuousAt_id hz₀.ne'
    have hB : ContinuousAt (fun w : ℝ => (1-p)/(1-w)) z :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) hcommon.ne'
    exact ((continuousAt_const.mul
      (hA.log (div_pos hp.1 hz₀).ne')).add
      (continuousAt_const.mul
        (hB.log (div_pos (sub_pos.mpr hp.2) hcommon).ne'))).continuousWithinAt
  have hlevel : t ∈ Icc (bernoulliKL p (rareRef p t))
      (bernoulliKL p (rareRef p (t+p))) :=
    ⟨hR.2.2.2, by linarith only [hL.2.2.1]⟩
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc' hlr hcont hlevel
  exact ⟨q, ⟨hL.1.trans_le hq.1, hq.2.trans hR.2.1⟩, hq, he⟩

private lemma reverse_control {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : 0 < q) (hqp : q ≤ p) :
    0 ≤ bernoulliKL q p ∧ bernoulliKL q p ≤ p/(1-p) := by
  have hc := sub_pos.mpr hp.2
  have hd := sub_pos.mpr (hqp.trans_lt hp.2)
  have hpin := binary_pinsker_of_mem_Icc hq.le (hqp.trans hp.2.le) hp.1 hp.2
  have hfirst : q*log (q/p) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hq.le
      (log_nonpos (div_nonneg hq.le hp.1.le) ((div_le_one hp.1).2 hqp))
  have he : (1-q)/(1-p)-1 = (p-q)/(1-p) := by
    field_simp [hc.ne']; ring
  have hlog := log_le_sub_one_of_pos (div_pos hd hc)
  rw [he] at hlog
  constructor
  · unfold bernoulliKL
    nlinarith only [hpin, sq_nonneg (q-p)]
  · calc
      bernoulliKL q p ≤ (1-q)*log ((1-q)/(1-p)) := by
        unfold bernoulliKL
        linarith only [hfirst]
      _ ≤ (1-q)*((p-q)/(1-p)) := mul_le_mul_of_nonneg_left hlog hd.le
      _ ≤ (p-q)/(1-p) :=
        mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hqp) hc.le)
          (by linarith only [hq])
      _ ≤ p/(1-p) := div_le_div_of_nonneg_right (by linarith only [hq]) hc.le

/-- **Prescribed binary divergence at a common boundary limit.**
Fix interior
Bernoulli biases tending to zero. For any sequence of nonnegative real
targets, another sequence of positive biases can be chosen no larger than
the first one so that every forward KL divergence equals its target. The
reverse divergences tend to zero. Each chosen bias lies in an explicit
multiplicative bracket, and its reverse divergence has a bound depending
only on the original bias. Divergences are measured in nats.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
§4.5, warning following Proposition 4.8, p. 78, exhibits a pair of Bernoulli
parameter sequences tending to zero whose forward divergence does not
vanish. Exact realization of arbitrary targets, the bracket, and the
reverse-direction estimate are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_kl_boundary_profile (p a : ℕ → ℝ)
    (hp : ∀ n, p n ∈ Ioo (0 : ℝ) 1) (ha : ∀ n, 0 ≤ a n)
    (hp₀ : Tendsto p atTop (𝓝 0)) :
    ∃ q : ℕ → ℝ,
      (∀ n, (0 < q n ∧ q n ≤ p n) ∧
        q n ∈ Icc (p n * exp (-((a n+p n)/p n)))
          (p n * exp (-(a n/p n))) ∧
        bernoulliKL (p n) (q n) = a n ∧
        bernoulliKL (q n) (p n) ≤ p n/(1-p n)) ∧
      Tendsto q atTop (𝓝 0) ∧
      Tendsto (fun n => bernoulliKL (q n) (p n)) atTop (𝓝 0) := by
  classical
  choose q hq hbr he using fun n => pick_reference (hp n) (ha n)
  have hr (n : ℕ) := reverse_control (hp n) (hq n).1 (hq n).2
  refine ⟨q, fun n => ⟨hq n, hbr n, he n, (hr n).2⟩,
    squeeze_zero (fun n => (hq n).1.le) (fun n => (hq n).2) hp₀, ?_⟩
  apply squeeze_zero (fun n => (hr n).1) (fun n => (hr n).2)
  have hlim := hp₀.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hp₀)
    (by norm_num : (1 : ℝ) - 0 ≠ 0)
  change Tendsto (fun n => p n / (1 - p n)) atTop (𝓝 ((0 : ℝ) / (1 - 0))) at hlim
  simpa only [zero_div] using hlim

end
end InformationTheory
