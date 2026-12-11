/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ChernoffInformation
public import MathlibExt.Probability.MarkovMixing

open scoped BigOperators
open MathlibExt.InformationTheory (bernoulliKL bernoulliMass)
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

namespace InformationTheory

-- The tangent at c to x log x, in homogeneous mass coordinates.
-- A zero numerator is valid and needs no logarithm of a positive ratio.
private lemma mass_log_tangent {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hc : 0 < c) :
    (1 + Real.log c) * x - c * y ≤ x * Real.log (x / y) := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · have hx0 : x = 0 := hzero.symm
    rw [hx0]
    simpa using (mul_nonneg hc.le hy.le)
  · have hcy : 0 < c * y := mul_pos hc hy
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hcy hpos)) hx
    rw [Real.log_div hcy.ne' hpos.ne', Real.log_mul hc.ne' hy.ne'] at h
    have he : x * (c * y / x - 1) = c * y - x := by
      field_simp [hpos.ne']
    rw [he] at h
    rw [Real.log_div hpos.ne' hy.ne']
    linarith only [h]

-- The two ratios straddle one. Their log gap and their ordinary gap
-- are both s, which is what makes the two supporting lines fit together.
private lemma support_parameters {s : ℝ} (hs : 0 < s) :
    let a := s / (Real.exp s - 1)
    0 < a ∧ a < 1 ∧ 1 < a+s ∧ Real.log (a+s) = Real.log a+s := by
  let a := s / (Real.exp s - 1)
  change 0 < a ∧ a < 1 ∧ 1 < a+s ∧ Real.log (a+s) = Real.log a+s
  have he := Real.add_one_lt_exp hs.ne'
  have hd : 0 < Real.exp s - 1 := by linarith
  have ha : 0 < a := div_pos hs hd
  have ha1 : a < 1 := (div_lt_one hd).mpr (by linarith)
  have had : a * (Real.exp s - 1) = s := div_mul_cancel₀ s hd.ne'
  have hbe : a+s = a * Real.exp s := by linarith only [had]
  have hneg := Real.add_one_lt_exp (neg_ne_zero.mpr hs.ne')
  rw [Real.exp_neg] at hneg
  have hsmall : (1-s) * Real.exp s < 1 := by
    calc
      (1-s) * Real.exp s = (-s+1) * Real.exp s := by ring
      _ < (Real.exp s)⁻¹ * Real.exp s :=
        mul_lt_mul_of_pos_right hneg (Real.exp_pos s)
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos s).ne'
  have hb1 : 1 < a+s := by
    by_contra! hbad
    have hw := mul_le_mul_of_nonneg_right hbad hd.le
    nlinarith only [hw, had, hsmall]
  refine ⟨ha, ha1, hb1, ?_⟩
  rw [hbe, Real.log_mul ha.ne' (Real.exp_pos s).ne', Real.log_exp]

private lemma support_bound {α : Type*} [Fintype α] {s a : ℝ}
    (ha : 0 < a) (hb : 0 < a + s)
    (hlog : Real.log (a + s) = Real.log a + s)
    (P Q : α → ℝ) (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (hac : ∀ i, Q i = 0 → P i = 0)
    (hP1 : ∑ i, P i = 1) (hQ1 : ∑ i, Q i = 1) :
    s * tvDist P Q + 1 + Real.log a - a ≤
      ∑ i, P i * Real.log (P i / Q i) := by
  classical
  have atom (i : α) :
      (1 + Real.log a + s/2) * P i - (a + s/2) * Q i +
        (s/2) * |P i - Q i| ≤ P i * Real.log (P i / Q i) := by
    by_cases hz : Q i = 0
    · simp [hz, hac i hz]
    · have hy : 0 < Q i := lt_of_le_of_ne (hQ i) (Ne.symm hz)
      by_cases hside : Q i ≤ P i
      · rw [abs_of_nonneg (sub_nonneg.mpr hside)]
        have h := mass_log_tangent (hP i) hy hb
        rw [hlog] at h
        linarith only [h]
      · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hside)))]
        have h := mass_log_tangent (hP i) hy ha
        linarith only [h]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => atom i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hP1, hQ1, mul_one] at h
  rw [tvDist_eq_sum_abs_sub_div_two]
  linarith only [h]

/-- **Sharp affine lower bounds for KL divergence in terms of total variation.**
For each positive slope $s$, set $a=s/(e^s-1)$. On a finite alphabet, laws
$P,Q$ with $P\ll Q$ satisfy
$D(P\Vert Q)\ge s\,\mathrm{TV}(P,Q)+1+\ln a-a$ in nats.
The two Bernoulli parameters $q=(1-a)/s$ and $p=(a+s)q$ lie strictly
between zero and one, with $q<p$. Their variation is $p-q$ and their
divergence is exactly the lower bound.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.5.2, (7.30), p. 131, gives a parameterization of the lower boundary
relating KL to total variation. The sharp finite-alphabet affine bounds and explicit binary
attainers are derived here, with $s=2t$ in the book's notation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem tight_kl_variation_support {α : Type*} [Fintype α]
    (s : ℝ) (hs : 0 < s) :
    let a := s / (Real.exp s - 1)
    let q := (1-a)/s
    let p := (a+s)*q
    (∀ P Q : α → ℝ,
      (∀ i, 0 ≤ P i) → (∀ i, 0 ≤ Q i) →
      (∀ i, Q i = 0 → P i = 0) →
      (∑ i, P i) = 1 → (∑ i, Q i) = 1 →
      s * tvDist P Q + 1 + Real.log a - a ≤
        ∑ i, P i * Real.log (P i / Q i)) ∧
    0 < q ∧ q < p ∧ p < 1 ∧
    tvDist (bernoulliMass p) (bernoulliMass q) = p-q ∧
    bernoulliKL p q = s*(p-q) + 1 + Real.log a - a := by
  let a := s / (Real.exp s - 1)
  let q := (1-a)/s
  let p := (a+s)*q
  obtain ⟨ha, ha1, hb1, hlog⟩ := support_parameters hs
  change 0 < a at ha
  change a < 1 at ha1
  change 1 < a+s at hb1
  change Real.log (a+s) = Real.log a+s at hlog
  have hq : 0 < q := div_pos (sub_pos.mpr ha1) hs
  have hq1 : q < 1 := (div_lt_one hs).mpr (by linarith only [hb1])
  have hsq : s*q = 1-a := by
    dsimp only [q]
    field_simp [hs.ne']
  have hpq : q < p := by
    change q < (a+s)*q
    nlinarith only [mul_pos (sub_pos.mpr hb1) hq]
  have hcomp : 1-p = a*(1-q) := by
    change 1-(a+s)*q = a*(1-q)
    nlinarith only [hsq]
  have hp1 : p < 1 := by
    linarith only [hcomp, mul_pos ha (sub_pos.mpr hq1)]
  have hr₁ : p/q = a+s :=
    (div_eq_iff hq.ne').mpr rfl
  have hr₀ : (1-p)/(1-q) = a :=
    (div_eq_iff (sub_pos.mpr hq1).ne').mpr hcomp
  refine ⟨support_bound ha (lt_trans zero_lt_one hb1) hlog,
    hq, hpq, hp1, ?_, ?_⟩
  · rw [tvDist_eq_sum_abs_sub_div_two, Fintype.sum_bool]
    simp only [bernoulliMass, Bool.false_eq_true, ↓reduceIte]
    rw [abs_of_nonneg (sub_nonneg.mpr hpq.le),
      abs_of_nonpos (show 1-p-(1-q) ≤ 0 by linarith only [hpq])]
    ring
  · change p * Real.log (p/q) + (1-p) * Real.log ((1-p)/(1-q)) =
        s*(p-q) + 1 + Real.log a - a
    rw [hr₁, hr₀, hlog]
    linarith only [hsq]

end InformationTheory
