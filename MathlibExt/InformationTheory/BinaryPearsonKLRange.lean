/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue
public import MathlibExt.InformationTheory.ChernoffInformation
public import MathlibExt.InformationTheory.FDivergence

open Set Real
open MathlibExt.InformationTheory (bernoulliKL bernoulliMass)
open MathlibExt.InformationTheory.FDivergence (fDiv)

namespace InformationTheory

noncomputable section

private lemma pearson_coin (p q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) :
    fDiv (fun u : ℝ => (u-1)^2) (bernoulliMass p) (bernoulliMass q) =
      (p-q)^2 / (q*(1-q)) := by
  simp only [fDiv, Fintype.sum_bool, bernoulliMass, Bool.false_eq_true, ↓reduceIte]
  field_simp [hq.1.ne', (sub_pos.mpr hq.2).ne']; ring

private lemma ratio_ne {p q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (h : p ≠ q) :
    p/q ≠ (1-p)/(1-q) := by
  intro he
  have hcross := (div_eq_div_iff hq.1.ne' (sub_pos.mpr hq.2).ne').mp he
  exact h (by linarith only [hcross])

private lemma log_mix_strict {p x y : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    p * log x + (1-p) * log y < log (p*x + (1-p)*y) := by
  have h := strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr hx) (mem_Ioi.mpr hy)
    hxy hp.1 (sub_pos.mpr hp.2) (show p + (1-p) = 1 by ring)
  simpa only [smul_eq_mul] using h

private lemma strict_bounds {p q c : ℝ} (hc : 0 < c)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hχ : (p - q) ^ 2 / (q * (1 - q)) = c) :
    bernoulliKL p q ∈ Ioo 0 (log (1+c)) := by
  have hp' := sub_pos.mpr hp.2
  have hq' := sub_pos.mpr hq.2
  have hpq : p ≠ q := by
    intro he
    rw [he, sub_self] at hχ
    norm_num at hχ
    linarith
  constructor
  · -- Under P, the inverse likelihood ratio has expectation one.
    have hj := log_mix_strict hp (div_pos hq.1 hp.1) (div_pos hq' hp')
      (ratio_ne hp hpq.symm)
    have hmean : p*(q/p) + (1-p)*((1-q)/(1-p)) = 1 := by
      field_simp [hp.1.ne', hp'.ne']; ring
    rw [hmean, log_one, log_div hq.1.ne' hp.1.ne',
      log_div hq'.ne' hp'.ne'] at hj
    unfold bernoulliKL
    rw [log_div hp.1.ne' hq.1.ne', log_div hp'.ne' hq'.ne']
    linarith only [hj]
  · -- Under P, the likelihood ratio itself has expectation 1 + χ².
    have hj := log_mix_strict hp (div_pos hp.1 hq.1) (div_pos hp' hq')
      (ratio_ne hq hpq)
    have hmean : p*(p/q) + (1-p)*((1-p)/(1-q)) =
        1 + (p-q)^2/(q*(1-q)) := by
      field_simp [hq.1.ne', hq'.ne']; ring
    rw [hmean, hχ] at hj
    exact hj

-- This is the KL along the constant-Pearson path, written using
-- negMulLog so there is no singular logarithm in the continuity proof.
private def curve (c t : ℝ) : ℝ :=
  (-t * negMulLog (t+c) + (t+c) * negMulLog t -
    c * negMulLog (1-t)) / (c+t^2)

private lemma curve_cont {c : ℝ} (hc : 0 < c) : Continuous (curve c) := by
  unfold curve
  apply Continuous.div
  · exact ((continuous_id.neg.mul
        (continuous_negMulLog.comp (continuous_id.add continuous_const))).add
        ((continuous_id.add continuous_const).mul continuous_negMulLog)).sub
        (continuous_const.mul
          (continuous_negMulLog.comp (continuous_const.sub continuous_id)))
  · fun_prop
  · intro t
    exact (add_pos_of_pos_of_nonneg hc (sq_nonneg t)).ne'

private lemma curve_zero (c : ℝ) : curve c 0 = 0 := by
  simp [curve, negMulLog]

private lemma curve_one {c : ℝ} (hc : 0 < c) : curve c 1 = log (1+c) := by
  have h : 1+c ≠ 0 := by linarith
  simp [curve, negMulLog, add_comm c 1]; field_simp [h]; ring

private lemma realize {c t : ℝ} (hc : 0 < c) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ p q : ℝ, p ∈ Ioo (0 : ℝ) 1 ∧ q ∈ Ioo (0 : ℝ) 1 ∧
      fDiv (fun u : ℝ => (u-1)^2) (bernoulliMass p) (bernoulliMass q) = c ∧
      bernoulliKL p q = curve c t := by
  let D := c+t^2
  let q := t^2/D
  let p := t*(t+c)/D
  have hD : 0 < D := add_pos_of_pos_of_nonneg hc (sq_nonneg t)
  have htc : 0 < t+c := add_pos ht.1 hc
  have hq : q ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (pow_pos ht.1 _) hD
    · apply (div_lt_one hD).2
      dsimp only [D]
      linarith
  have hp : p ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (mul_pos ht.1 htc) hD
    · apply (div_lt_one hD).2
      dsimp only [D]
      nlinarith only [mul_pos hc (sub_pos.mpr ht.2)]
  have hqc : 1-q = c/D := by
    change 1 - t^2/D = c/D
    field_simp [hD.ne']; dsimp only [D]; ring
  have hpc : 1-p = c*(1-t)/D := by
    change 1 - t*(t+c)/D = c*(1-t)/D
    field_simp [hD.ne']; dsimp only [D]; ring
  have htrue : p/q = (t+c)/t := by
    apply (div_eq_iff hq.1.ne').2
    dsimp only [p, q]
    field_simp [hD.ne', ht.1.ne']
  have hfalse : (1-p)/(1-q) = 1-t := by
    apply (div_eq_iff (sub_pos.mpr hq.2).ne').2
    rw [hpc, hqc]
    ring
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · rw [pearson_coin p q hq]
    apply (div_eq_iff (mul_pos hq.1 (sub_pos.mpr hq.2)).ne').2
    rw [hqc]
    dsimp only [p, q]
    field_simp [hD.ne']; ring
  · unfold bernoulliKL
    rw [htrue, hfalse, log_div htc.ne' ht.1.ne', hpc]
    change (t*(t+c)/D) * (log (t+c)-log t) +
        (c*(1-t)/D) * log (1-t) =
      (-t * negMulLog (t+c) + (t+c)*negMulLog t - c*negMulLog (1-t))/D
    unfold negMulLog
    field_simp [hD.ne']; ring

/-- **Exact binary KL range at fixed Pearson divergence.**
Fix $c>0$.
For two Bernoulli distributions whose success probabilities are strictly
between zero and one, restrict their directed Pearson divergence to be
exactly $c$. The set of KL divergences of those same ordered pairs, in nats,
is the open interval from zero to $\ln(1+c)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.6, (7.34) and the following sentence, p. 133, gives the upper comparison
and notes there is no positive universal lower bound. The exact open range for binary
full-support pairs, including attainment of every interior value, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_pearson_kl_range (c : ℝ) (hc : 0 < c) :
    {d : ℝ | ∃ p q : ℝ, p ∈ Ioo (0 : ℝ) 1 ∧ q ∈ Ioo (0 : ℝ) 1 ∧
      fDiv (fun u : ℝ => (u-1)^2) (bernoulliMass p) (bernoulliMass q) = c ∧
      bernoulliKL p q = d} = Ioo 0 (log (1+c)) := by
  ext d
  constructor
  · rintro ⟨p, q, hp, hq, hχ, rfl⟩
    rw [pearson_coin p q hq] at hχ
    exact strict_bounds hc hp hq hχ
  · intro hd
    have hlevel : d ∈ Ioo (curve c 0) (curve c 1) := by
      rwa [curve_zero, curve_one hc]
    obtain ⟨t, ht, he⟩ :=
      intermediate_value_Ioo (zero_le_one : (0:ℝ) ≤ 1)
        (curve_cont hc).continuousOn hlevel
    obtain ⟨p, q, hp, hq, hχ, hkl⟩ := realize hc ht
    exact ⟨p, q, hp, hq, hχ, hkl.trans he⟩

end
end InformationTheory
