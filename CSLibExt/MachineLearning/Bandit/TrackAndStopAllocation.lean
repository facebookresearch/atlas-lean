/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.IdentificationCharacteristicTime
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Ultrafilter
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Optimal sampling proportions for Bernoulli best-arm identification

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Section 2.2: Lemma 3, Lemma 4
and Theorem 5 (publisher-PDF p. 5) and Proposition 6 (publisher-PDF p. 6), with Appendix A.1–A.3
(publisher-PDF pp. 17–19).
-/

public section

open Finset Filter Topology
open MathlibExt.InformationTheory (binaryRelativeEntropy binaryRelativeEntropy_eq_ofReal)
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

namespace BernoulliIdentificationInstance

/-! ### Real binary divergence on the open unit interval -/

private noncomputable def kl (x y : ℝ) : ℝ :=
  x * (Real.log x - Real.log y) + (1 - x) * (Real.log (1 - x) - Real.log (1 - y))

private lemma kl_self (x : ℝ) : kl x x = 0 := by simp [kl]

private lemma kl_nonneg {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    0 ≤ kl x y := by
  have hx : x ≠ 0 := hx0.ne'
  have hx' : 1 - x ≠ 0 := (sub_pos.2 hx1).ne'
  have h1 : Real.log y - Real.log x ≤ y / x - 1 := by
    rw [← Real.log_div hy0.ne' hx]; exact Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have h2 : Real.log (1 - y) - Real.log (1 - x) ≤ (1 - y) / (1 - x) - 1 := by
    rw [← Real.log_div (sub_pos.2 hy1).ne' hx']
    exact Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hy1) (sub_pos.2 hx1))
  have e1 : x * (y / x) = y := mul_div_cancel₀ y hx
  have e2 : (1 - x) * ((1 - y) / (1 - x)) = 1 - y := mul_div_cancel₀ (1 - y) hx'
  have m1 := mul_le_mul_of_nonneg_left h1 hx0.le
  have m2 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 hx1).le
  unfold kl
  linarith

private lemma kl_pos {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hxy : x ≠ y) : 0 < kl x y := by
  have hx : x ≠ 0 := hx0.ne'
  have hx' : 1 - x ≠ 0 := (sub_pos.2 hx1).ne'
  have hne : y / x ≠ 1 := fun h => hxy ((div_eq_one_iff_eq hx).1 h).symm
  have h1 : Real.log y - Real.log x < y / x - 1 := by
    rw [← Real.log_div hy0.ne' hx]; exact Real.log_lt_sub_one_of_pos (div_pos hy0 hx0) hne
  have h2 : Real.log (1 - y) - Real.log (1 - x) ≤ (1 - y) / (1 - x) - 1 := by
    rw [← Real.log_div (sub_pos.2 hy1).ne' hx']
    exact Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hy1) (sub_pos.2 hx1))
  have e1 : x * (y / x) = y := mul_div_cancel₀ y hx
  have e2 : (1 - x) * ((1 - y) / (1 - x)) = 1 - y := mul_div_cancel₀ (1 - y) hx'
  have m1 := mul_lt_mul_of_pos_left h1 hx0
  have m2 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 hx1).le
  unfold kl
  linarith

private lemma eq_of_kl_eq_zero {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y)
    (hy1 : y < 1) (h : kl x y = 0) : x = y := by
  by_contra hxy
  exact (kl_pos hx0 hx1 hy0 hy1 hxy).ne' h

/-- The divergence from `q` increases on `[q, 1)`. -/
private lemma kl_le_kl_right {q y₁ y₂ : ℝ} (hq0 : 0 < q) (hqy : q ≤ y₁) (hy : y₁ ≤ y₂)
    (hy₂ : y₂ < 1) : kl q y₁ ≤ kl q y₂ := by
  have hy₁0 : 0 < y₁ := hq0.trans_le hqy
  have hy₁1 : y₁ < 1 := hy.trans_lt hy₂
  have hA : Real.log y₁ ≤ Real.log y₂ := Real.log_le_log hy₁0 hy
  have hB : Real.log (1 - y₂) ≤ Real.log (1 - y₁) := Real.log_le_log (by linarith) (by linarith)
  have h0 := kl_nonneg hy₁0 hy₁1 (hy₁0.trans_le hy) hy₂
  have h3 := mul_nonneg (sub_nonneg.2 hqy) (add_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hB))
  unfold kl at h0 ⊢
  nlinarith

/-- The divergence from `p` decreases on `(0, p]`. -/
private lemma kl_le_kl_left {p x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (hxp : x₂ ≤ p)
    (hp1 : p < 1) : kl p x₂ ≤ kl p x₁ := by
  have hx₂1 : x₂ < 1 := hxp.trans_lt hp1
  have hA : Real.log x₁ ≤ Real.log x₂ := Real.log_le_log hx₁ hx
  have hB : Real.log (1 - x₂) ≤ Real.log (1 - x₁) := Real.log_le_log (by linarith) (by linarith)
  have h0 := kl_nonneg (hx₁.trans_le hx) hx₂1 hx₁ (hx.trans_lt hx₂1)
  have h3 := mul_nonneg (sub_nonneg.2 hxp) (add_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hB))
  unfold kl at h0 ⊢
  nlinarith

private lemma tendsto_kl {ι : Type*} {L : Filter ι} {f g : ι → ℝ} {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hf : Tendsto f L (𝓝 x)) (hg : Tendsto g L (𝓝 y)) :
    Tendsto (fun i => kl (f i) (g i)) L (𝓝 (kl x y)) := by
  have h1x : Tendsto (fun i => 1 - f i) L (𝓝 (1 - x)) := tendsto_const_nhds.sub hf
  have h1y : Tendsto (fun i => 1 - g i) L (𝓝 (1 - y)) := tendsto_const_nhds.sub hg
  exact (hf.mul ((hf.log hx0.ne').sub (hg.log hy0.ne'))).add
    (h1x.mul ((h1x.log (sub_pos.2 hx1).ne').sub (h1y.log (sub_pos.2 hy1).ne')))

/-! ### Pooling two arms -/

private noncomputable def pooled (p q s t : ℝ) : ℝ := (s * p + t * q) / (s + t)

private noncomputable def pairCost (p q s t z : ℝ) : ℝ := s * kl p z + t * kl q z

private noncomputable def pairRate (p q s t : ℝ) : ℝ := pairCost p q s t (pooled p q s t)

private lemma weighted_pos {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t)
    (ha : 0 < a) (hb : 0 < b) : 0 < s * a + t * b := by
  rcases hs.eq_or_lt with h | h
  · subst h; simp only [zero_mul, zero_add] at hst ⊢; exact mul_pos hst hb
  · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg ht hb.le)

private lemma pooled_mem {p q s t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t) :
    0 < pooled p q s t ∧ pooled p q s t < 1 := by
  unfold pooled
  refine ⟨div_pos (weighted_pos hs ht hst hp0 hq0) hst, (div_lt_one hst).2 ?_⟩
  have := weighted_pos hs ht hst (sub_pos.2 hp1) (sub_pos.2 hq1)
  linarith

private lemma pooled_mem_Icc {p q s t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hs : 0 ≤ s) (ht : 0 ≤ t) : pooled p q s t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold pooled
  rcases (add_nonneg hs ht).eq_or_lt with h | h
  · rw [← h, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨div_nonneg (add_nonneg (mul_nonneg hs hp0) (mul_nonneg ht hq0)) h.le,
      (div_le_one h).2 ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hp1 hs, mul_le_mul_of_nonneg_left hq1 ht]

private lemma mul_pooled {p q s t : ℝ} (hst : 0 < s + t) :
    (s + t) * pooled p q s t = s * p + t * q := mul_div_cancel₀ _ hst.ne'

private lemma pooled_ne_left {p q s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hpq : p ≠ q) :
    pooled p q s t ≠ p := by
  intro h
  have e := mul_pooled (p := p) (q := q) (by linarith : 0 < s + t)
  rw [h] at e
  have : t * (q - p) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact ht.ne' h0
  · exact hpq (by linarith)

/-- Compensation identity: the cost of a common value `z` exceeds the pooled cost by the
divergence of the pooled mean from `z`. -/
private lemma pairCost_eq_pairRate_add {p q s t z : ℝ} (hst : 0 < s + t) :
    pairCost p q s t z = pairRate p q s t + (s + t) * kl (pooled p q s t) z := by
  have hm := mul_pooled (p := p) (q := q) hst
  unfold pairRate pairCost kl
  generalize pooled p q s t = m at hm ⊢
  linear_combination (Real.log (1 - m) - Real.log (1 - z) - (Real.log m - Real.log z)) * hm

private lemma pairRate_le_pairCost {p q s t z : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hz0 : 0 < z) (hz1 : z < 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    pairRate p q s t ≤ pairCost p q s t z := by
  rcases (add_nonneg hs ht).eq_or_lt with h | hst
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    subst hs0 ht0; simp [pairRate, pairCost]
  · rw [pairCost_eq_pairRate_add hst]
    obtain ⟨hm0, hm1⟩ := pooled_mem hp0 hp1 hq0 hq1 hs ht hst
    exact le_add_of_nonneg_right (mul_nonneg hst.le (kl_nonneg hm0 hm1 hz0 hz1))

private lemma exists_pairRate_eq {p q s t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ z, 0 < z ∧ z < 1 ∧ pairRate p q s t = pairCost p q s t z := by
  rcases (add_nonneg hs ht).eq_or_lt with h | hst
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    subst hs0 ht0
    exact ⟨1 / 2, by norm_num, by norm_num, by simp [pairRate, pairCost]⟩
  · obtain ⟨hm0, hm1⟩ := pooled_mem hp0 hp1 hq0 hq1 hs ht hst
    exact ⟨_, hm0, hm1, rfl⟩

private lemma pairCost_nonneg {p q s t z : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hz0 : 0 < z) (hz1 : z < 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ pairCost p q s t z :=
  add_nonneg (mul_nonneg hs (kl_nonneg hp0 hp1 hz0 hz1))
    (mul_nonneg ht (kl_nonneg hq0 hq1 hz0 hz1))

private lemma pairRate_nonneg {p q s t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ pairRate p q s t := by
  obtain ⟨z, hz0, hz1, h⟩ := exists_pairRate_eq hp0 hp1 hq0 hq1 hs ht
  rw [h]; exact pairCost_nonneg hp0 hp1 hq0 hq1 hz0 hz1 hs ht

/-- Joint concavity and positive homogeneity of the pooled cost. -/
private lemma pairRate_add_le {p q s t s' t' α β : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : 0 ≤ s') (ht' : 0 ≤ t')
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    α * pairRate p q s t + β * pairRate p q s' t' ≤
      pairRate p q (α * s + β * s') (α * t + β * t') := by
  obtain ⟨z, hz0, hz1, hz⟩ := exists_pairRate_eq hp0 hp1 hq0 hq1
    (add_nonneg (mul_nonneg hα hs) (mul_nonneg hβ hs'))
    (add_nonneg (mul_nonneg hα ht) (mul_nonneg hβ ht'))
  rw [hz]
  have e : pairCost p q (α * s + β * s') (α * t + β * t') z =
      α * pairCost p q s t z + β * pairCost p q s' t' z := by unfold pairCost; ring
  rw [e]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pairRate_le_pairCost hp0 hp1 hq0 hq1 hz0 hz1 hs ht) hα)
    (mul_le_mul_of_nonneg_left (pairRate_le_pairCost hp0 hp1 hq0 hq1 hz0 hz1 hs' ht') hβ)

private lemma pairRate_zero_right {p q s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hs : 0 ≤ s) : pairRate p q s 0 = 0 :=
  le_antisymm ((pairRate_le_pairCost hp0 hp1 hq0 hq1 hp0 hp1 hs le_rfl).trans_eq
    (by simp [pairCost, kl_self])) (pairRate_nonneg hp0 hp1 hq0 hq1 hs le_rfl)

private lemma pairRate_zero_left {p q t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (ht : 0 ≤ t) : pairRate p q 0 t = 0 :=
  le_antisymm ((pairRate_le_pairCost hp0 hp1 hq0 hq1 hq0 hq1 le_rfl ht).trans_eq
    (by simp [pairCost, kl_self])) (pairRate_nonneg hp0 hp1 hq0 hq1 le_rfl ht)

/-- More weight on the first arm strictly increases the pooled cost. -/
private lemma pairRate_lt_pairRate_add {p q s t ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hpq : p ≠ q) (hs : 0 ≤ s) (ht : 0 < t) (hε : 0 < ε) :
    pairRate p q s t < pairRate p q (s + ε) t := by
  have hs' : 0 ≤ s + ε := by linarith
  have hst : 0 < s + ε + t := by linarith
  obtain ⟨hm0, hm1⟩ := pooled_mem hp0 hp1 hq0 hq1 hs' ht.le hst
  have hpos := kl_pos hp0 hp1 hm0 hm1 (pooled_ne_left hs' ht hpq).symm
  have hle := pairRate_le_pairCost hp0 hp1 hq0 hq1 hm0 hm1 hs ht.le
  have e : pairRate p q (s + ε) t =
      pairCost p q s t (pooled p q (s + ε) t) + ε * kl p (pooled p q (s + ε) t) := by
    unfold pairRate pairCost; ring
  rw [e]
  nlinarith [mul_pos hε hpos]

private lemma pairRate_pos {p q s t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hpq : p ≠ q) (hs : 0 < s) (ht : 0 < t) : 0 < pairRate p q s t := by
  have := pairRate_lt_pairRate_add (s := 0) (ε := s) hp0 hp1 hq0 hq1 hpq le_rfl ht hs
  rwa [pairRate_zero_left hp0 hp1 hq0 hq1 ht.le, zero_add] at this

/-- Equality in concavity forces proportional weights. -/
private lemma mul_eq_of_pairRate_add_eq {p q s t s' t' α β : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hpq : p ≠ q) (hs : 0 < s) (ht : 0 < t) (hs' : 0 < s')
    (ht' : 0 < t') (hα : 0 < α) (hβ : 0 < β)
    (h : pairRate p q (α * s + β * s') (α * t + β * t') =
      α * pairRate p q s t + β * pairRate p q s' t') :
    s * t' = s' * t := by
  have hS : 0 ≤ α * s + β * s' := by positivity
  have hT : 0 ≤ α * t + β * t' := by positivity
  have hST : 0 < α * s + β * s' + (α * t + β * t') := by positivity
  have hst : 0 < s + t := by linarith
  have hst' : 0 < s' + t' := by linarith
  obtain ⟨hM0, hM1⟩ := pooled_mem hp0 hp1 hq0 hq1 hS hT hST
  obtain ⟨hm0, hm1⟩ := pooled_mem hp0 hp1 hq0 hq1 hs.le ht.le hst
  obtain ⟨hm0', hm1'⟩ := pooled_mem hp0 hp1 hq0 hq1 hs'.le ht'.le hst'
  have e : pairRate p q (α * s + β * s') (α * t + β * t') =
      α * pairCost p q s t (pooled p q (α * s + β * s') (α * t + β * t')) +
        β * pairCost p q s' t' (pooled p q (α * s + β * s') (α * t + β * t')) := by
    unfold pairRate pairCost; ring
  rw [e, pairCost_eq_pairRate_add hst, pairCost_eq_pairRate_add hst'] at h
  have k1 := kl_nonneg hm0 hm1 hM0 hM1
  have k2 := kl_nonneg hm0' hm1' hM0 hM1
  have p1 := mul_nonneg hα.le (mul_nonneg hst.le k1)
  have p2 := mul_nonneg hβ.le (mul_nonneg hst'.le k2)
  have z1 : α * ((s + t) * kl (pooled p q s t) (pooled p q (α * s + β * s') (α * t + β * t')))
      = 0 := by linarith
  have z2 : β * ((s' + t') *
      kl (pooled p q s' t') (pooled p q (α * s + β * s') (α * t + β * t'))) = 0 := by linarith
  have q1 := eq_of_kl_eq_zero hm0 hm1 hM0 hM1
    ((mul_eq_zero.1 ((mul_eq_zero.1 z1).resolve_left hα.ne')).resolve_left hst.ne')
  have q2 := eq_of_kl_eq_zero hm0' hm1' hM0 hM1
    ((mul_eq_zero.1 ((mul_eq_zero.1 z2).resolve_left hβ.ne')).resolve_left hst'.ne')
  have h1 := mul_pooled (p := p) (q := q) hst
  have h2 := mul_pooled (p := p) (q := q) hst'
  rw [q1] at h1
  rw [q2] at h2
  generalize pooled p q (α * s + β * s') (α * t + β * t') = M at h1 h2
  have key : (s * t' - s' * t) * (p - q) = 0 := by
    linear_combination (-(s' + t')) * h1 + (s + t) * h2
  rcases mul_eq_zero.1 key with h0 | h0
  · linarith
  · exact absurd (sub_eq_zero.1 h0) hpq

/-- Two-point lower bound: any alternative pair with the second value at least the first costs
at least the pooled cost. -/
private lemma pairRate_le_of_le {p q s t x y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hqp : q < p) (hx0 : 0 < x) (hy1 : y < 1) (hxy : x ≤ y) (hs : 0 ≤ s)
    (ht : 0 ≤ t) : pairRate p q s t ≤ s * kl p x + t * kl q y := by
  rcases le_or_gt q x with hqx | hxq
  · have hx1 : x < 1 := hxy.trans_lt hy1
    refine (pairRate_le_pairCost hp0 hp1 hq0 hq1 hx0 hx1 hs ht).trans ?_
    unfold pairCost
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (kl_le_kl_right hq0 hqx hxy hy1) ht)
  · refine (pairRate_le_pairCost hp0 hp1 hq0 hq1 hq0 hq1 hs ht).trans ?_
    unfold pairCost
    rw [kl_self, mul_zero, add_zero]
    have h1 : kl p q ≤ kl p x := kl_le_kl_left hx0 hxq.le hqp.le hp1
    have h2 : 0 ≤ kl q y := kl_nonneg hq0 hq1 (hx0.trans_le hxy) hy1
    nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_nonneg ht h2]

private lemma tendsto_pairCost {ι : Type*} {L : Filter ι} {f g u v : ι → ℝ} {p q s t z : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hz0 : 0 < z) (hz1 : z < 1)
    (hf : Tendsto f L (𝓝 p)) (hg : Tendsto g L (𝓝 q)) (hu : Tendsto u L (𝓝 s))
    (hv : Tendsto v L (𝓝 t)) :
    Tendsto (fun i => pairCost (f i) (g i) (u i) (v i) z) L (𝓝 (pairCost p q s t z)) :=
  (hu.mul (tendsto_kl hp0 hp1 hz0 hz1 hf tendsto_const_nhds)).add
    (hv.mul (tendsto_kl hq0 hq1 hz0 hz1 hg tendsto_const_nhds))

private lemma tendsto_pairRate {ι : Type*} {L : Filter ι} {f g : ι → ℝ} {p q s t : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : 0 < s + t) (hf : Tendsto f L (𝓝 p)) (hg : Tendsto g L (𝓝 q)) :
    Tendsto (fun i => pairRate (f i) (g i) s t) L (𝓝 (pairRate p q s t)) := by
  obtain ⟨hm0, hm1⟩ := pooled_mem hp0 hp1 hq0 hq1 hs ht hst
  have hm : Tendsto (fun i => pooled (f i) (g i) s t) L (𝓝 (pooled p q s t)) :=
    (((tendsto_const_nhds.mul hf).add (tendsto_const_nhds.mul hg)).div tendsto_const_nhds
      hst.ne')
  exact (tendsto_const_nhds.mul (tendsto_kl hp0 hp1 hm0 hm1 hf hm)).add
    (tendsto_const_nhds.mul (tendsto_kl hq0 hq1 hm0 hm1 hg hm))

/-! ### Real objective on the simplex -/

private abbrev pr (μ : BernoulliIdentificationInstance k) (a : Fin k) : ℝ := μ.prob a

private lemma pr_pos (μ : BernoulliIdentificationInstance k) (a : Fin k) : 0 < μ.pr a :=
  (μ.interior a).1

private lemma pr_lt_one (μ : BernoulliIdentificationInstance k) (a : Fin k) : μ.pr a < 1 :=
  (μ.interior a).2

private lemma pr_lt_best (μ : BernoulliIdentificationInstance k) {a : Fin k} (ha : a ≠ μ.best) :
    μ.pr a < μ.pr μ.best :=
  μ.uniqueBest a ha

private noncomputable def mkInst (q : Fin k → ℝ) (hq : ∀ a, 0 < q a ∧ q a < 1) (c : Fin k)
    (hc : ∀ a, a ≠ c → q a < q c) : BernoulliIdentificationInstance k where
  prob a := ⟨q a, (hq a).1.le, (hq a).2.le⟩
  interior := hq
  best := c
  uniqueBest := hc

private lemma exists_alt [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k) :
    Nonempty {l : BernoulliIdentificationInstance k // l.best ≠ μ.best} := by
  obtain ⟨c, hc⟩ := exists_ne μ.best
  refine ⟨⟨mkInst (fun a => if a = c then 2 / 3 else 1 / 3) (fun a => ?_) c (fun a ha => ?_),
    hc⟩⟩
  · split_ifs <;> norm_num
  · norm_num [ha]

private def simplex (k : ℕ) : Set (Fin k → ℝ) := {w | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1}

private lemma isCompact_simplex : IsCompact (simplex k) := by
  have hc : IsClosed (simplex k) := by
    have : simplex k = (⋂ a, {w : Fin k → ℝ | 0 ≤ w a}) ∩ {w | ∑ a, w a = 1} := by
      ext w; simp [simplex]
    rw [this]
    exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro w hw
  refine ⟨fun a => hw.1 a, fun a => ?_⟩
  calc w a ≤ ∑ c, w c := single_le_sum (fun c _ => hw.1 c) (mem_univ a)
    _ = 1 := hw.2

private lemma uniform_mem [NeZero k] : (fun _ : Fin k => (1 : ℝ) / k) ∈ simplex k := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  refine ⟨fun _ => by positivity, ?_⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private noncomputable def weights (v : PMF (Fin k)) : Fin k → ℝ := fun a => (v a).toReal

private lemma weights_mem (v : PMF (Fin k)) : weights v ∈ simplex k := by
  refine ⟨fun a => ENNReal.toReal_nonneg, ?_⟩
  have h := v.tsum_coe
  rw [tsum_fintype] at h
  simp only [weights]
  rw [← ENNReal.toReal_sum (fun a _ => v.apply_ne_top a), h, ENNReal.toReal_one]

private noncomputable def ofWeights (w : Fin k → ℝ) (hw : w ∈ simplex k) : PMF (Fin k) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw.1 a), hw.2, ENNReal.ofReal_one])

private lemma weights_ofWeights {w : Fin k → ℝ} (hw : w ∈ simplex k) :
    weights (ofWeights w hw) = w := by
  funext a; simp [weights, ofWeights, ENNReal.toReal_ofReal (hw.1 a)]

private lemma apply_eq_ofReal_weights (v : PMF (Fin k)) (a : Fin k) :
    v a = ENNReal.ofReal (weights v a) :=
  (ENNReal.ofReal_toReal (v.apply_ne_top a)).symm

private lemma eq_of_weights_eq {v v' : PMF (Fin k)} (h : weights v = weights v') : v = v' := by
  ext a; rw [apply_eq_ofReal_weights v, apply_eq_ofReal_weights v', h]

private lemma bre_eq (x y : unitInterval) (hx : 0 < (x : ℝ) ∧ (x : ℝ) < 1)
    (hy : 0 < (y : ℝ) ∧ (y : ℝ) < 1) :
    binaryRelativeEntropy x y = ENNReal.ofReal (kl x y) := by
  have h0 : y = 0 → x = 0 := fun h => by rw [h] at hy; simp at hy
  have h1 : y = 1 → x = 1 := fun h => by rw [h] at hy; simp at hy
  rw [binaryRelativeEntropy_eq_ofReal x y h0 h1]
  congr 1
  unfold kl
  rw [Real.log_div hx.1.ne' hy.1.ne', Real.log_div (sub_pos.2 hx.2).ne' (sub_pos.2 hy.2).ne']

private lemma cost_eq (μ l : BernoulliIdentificationInstance k) (v : PMF (Fin k)) :
    ∑ a, v a * binaryRelativeEntropy (μ.prob a) (l.prob a) =
      ENNReal.ofReal (∑ a, weights v a * kl (μ.pr a) (l.pr a)) := by
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun a => weights v a * kl (μ.pr a) (l.pr a))
    (fun a _ => mul_nonneg ENNReal.toReal_nonneg
    (kl_nonneg (μ.pr_pos a) (μ.pr_lt_one a) (l.pr_pos a) (l.pr_lt_one a)))]
  refine sum_congr rfl fun a _ => ?_
  rw [bre_eq _ _ (μ.interior a) (l.interior a), ENNReal.ofReal_mul ((weights_mem v).1 a),
    ← apply_eq_ofReal_weights]

private lemma iInf_ofReal {ι : Sort*} [Nonempty ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ⨅ i, ENNReal.ofReal (f i) = ENNReal.ofReal (⨅ i, f i) :=
  (Monotone.map_ciInf_of_continuousAt ENNReal.continuous_ofReal.continuousAt
    (fun _ _ h => ENNReal.ofReal_le_ofReal h) ⟨0, by rintro _ ⟨i, rfl⟩; exact hf i⟩).symm

/-- **Information rate of a sampling allocation.** Let $\mu$ be an interior Bernoulli instance with
a unique best arm and let $w$ be sampling proportions, a probability mass function on the arms. The
information rate of $w$ is $\inf_\lambda\sum_a w_a\,d(\mu_a,\lambda_a)$ in $[0,+\infty]$, the
infimum over all interior Bernoulli instances $\lambda$ whose unique best arm differs from that of
$\mu$, where $d$ is binary relative entropy in nats.

Scope: defined for every number of arms; with a single arm no such $\lambda$ exists and the rate is
$+\infty$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Section 2.1, definition of
$\operatorname{Alt}(\mu)$ (publisher-PDF p. 3), and equation (1) (publisher-PDF p. 4). -/
@[expose] noncomputable def allocationRate (μ : BernoulliIdentificationInstance k)
    (w : PMF (Fin k)) : ℝ≥0∞ :=
  ⨅ l : {l : BernoulliIdentificationInstance k // l.best ≠ μ.best},
    ∑ a, w a * binaryRelativeEntropy (μ.prob a) (l.val.prob a)

/-- **Characteristic time as a max–min.** For every interior Bernoulli instance $\mu$ with a unique
best arm, the characteristic time $T^*(\mu)$ is the reciprocal, in $[0,+\infty]$, of the supremum
over all sampling proportions $w$ of the information rate of $w$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), equation (1) (publisher-PDF
p. 4). -/
theorem characteristicTime_eq_inv_iSup_allocationRate (μ : BernoulliIdentificationInstance k) :
    μ.characteristicTime = (⨆ w, μ.allocationRate w)⁻¹ := rfl

private noncomputable def objective (μ : BernoulliIdentificationInstance k) (w : Fin k → ℝ) :
    ℝ :=
  ⨅ l : {l : BernoulliIdentificationInstance k // l.best ≠ μ.best},
    ∑ a, w a * kl (μ.pr a) (l.1.pr a)

private lemma allocationRate_eq_ofReal_objective [Nontrivial (Fin k)]
    (μ : BernoulliIdentificationInstance k) (v : PMF (Fin k)) :
    μ.allocationRate v = ENNReal.ofReal (μ.objective (weights v)) := by
  have := exists_alt μ
  unfold allocationRate objective
  simp_rw [cost_eq]
  exact iInf_ofReal fun l => sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
    (kl_nonneg (μ.pr_pos a) (μ.pr_lt_one a) (l.1.pr_pos a) (l.1.pr_lt_one a))

private lemma upperSemicontinuousOn_objective
    (μ : BernoulliIdentificationInstance k) :
    UpperSemicontinuousOn μ.objective (simplex k) := by
  unfold objective
  refine upperSemicontinuousOn_ciInf (fun w hw => ⟨0, ?_⟩) (fun l => ?_)
  · rintro _ ⟨l, rfl⟩
    exact sum_nonneg fun a _ => mul_nonneg (hw.1 a)
      (kl_nonneg (μ.pr_pos a) (μ.pr_lt_one a) (l.1.pr_pos a) (l.1.pr_lt_one a))
  · exact (by fun_prop : Continuous fun w : Fin k → ℝ =>
      ∑ a, w a * kl (μ.pr a) (l.1.pr a)).continuousOn.upperSemicontinuousOn

private lemma two_le [h : Nontrivial (Fin k)] : 2 ≤ k := Fin.nontrivial_iff_two_le.1 h

private lemma isEmpty_alt [Subsingleton (Fin k)] (μ : BernoulliIdentificationInstance k) :
    IsEmpty {l : BernoulliIdentificationInstance k // l.best ≠ μ.best} :=
  ⟨fun l => l.2 (Subsingleton.elim _ _)⟩

private lemma allocationRate_eq_top [Subsingleton (Fin k)]
    (μ : BernoulliIdentificationInstance k) (v : PMF (Fin k)) : μ.allocationRate v = ⊤ := by
  have := isEmpty_alt μ
  unfold allocationRate
  exact iInf_of_empty _

/-- **The max–min defining the characteristic time is attained.** For every interior Bernoulli
instance $\mu$ with a unique best arm, some sampling proportions $w$ have information rate equal to
the supremum of the information rate over all sampling proportions.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), the discussion following
equation (1) (publisher-PDF p. 4), where the authors state that the supremum is a maximum and
define $w^*(\mu)$ as a maximizing allocation. -/
theorem exists_allocationRate_eq_iSup (μ : BernoulliIdentificationInstance k) :
    ∃ w : PMF (Fin k), μ.allocationRate w = ⨆ v, μ.allocationRate v := by
  rcases subsingleton_or_nontrivial (Fin k) with hk | hk
  · have : Nonempty (PMF (Fin k)) := ⟨PMF.pure μ.best⟩
    refine ⟨PMF.pure μ.best, ?_⟩
    simp only [allocationRate_eq_top, iSup_const]
  · have : NeZero k := ⟨by have := two_le (k := k); omega⟩
    obtain ⟨w, hw, hmax⟩ := (upperSemicontinuousOn_objective μ).exists_isMaxOn
      ⟨_, uniform_mem⟩ isCompact_simplex
    refine ⟨ofWeights w hw, le_antisymm (le_iSup _ _) (iSup_le fun v => ?_)⟩
    rw [allocationRate_eq_ofReal_objective, allocationRate_eq_ofReal_objective,
      weights_ofWeights]
    exact ENNReal.ofReal_le_ofReal (isMaxOn_iff.1 hmax _ (weights_mem v))

/-- **Optimal sampling proportions.** For an interior Bernoulli instance $\mu$ with a unique best
arm, sampling proportions $w^*(\mu)$ whose information rate equals the supremum of the information
rate over all sampling proportions.

Scope: defined for every number of arms by choosing one maximizer; the maximizer is unique by the
uniqueness theorem below, so the choice does not matter. With a single arm it is the point mass at
that arm.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), the definition of $w^*(\mu)$
as a maximizing allocation following equation (1) (publisher-PDF p. 4). -/
noncomputable def optimalAllocation (μ : BernoulliIdentificationInstance k) : PMF (Fin k) :=
  Classical.choose μ.exists_allocationRate_eq_iSup

/-- **Optimal proportions attain the max–min.** For every interior Bernoulli instance $\mu$ with a
unique best arm, the information rate of $w^*(\mu)$ equals the supremum of the information rate over
all sampling proportions.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), the definition of $w^*(\mu)$
as a maximizing allocation following equation (1) (publisher-PDF p. 4). -/
theorem allocationRate_optimalAllocation (μ : BernoulliIdentificationInstance k) :
    μ.allocationRate μ.optimalAllocation = ⨆ v, μ.allocationRate v :=
  Classical.choose_spec μ.exists_allocationRate_eq_iSup


/-! ### Lemma 3: reduction to pooled pairs -/

private noncomputable def armRate (μ : BernoulliIdentificationInstance k) (w : Fin k → ℝ)
    (a : Fin k) : ℝ :=
  pairRate (μ.pr μ.best) (μ.pr a) (w μ.best) (w a)

private lemma erase_nonempty [Nontrivial (Fin k)] (b : Fin k) : (univ.erase b).Nonempty := by
  obtain ⟨a, ha⟩ := exists_ne b
  exact ⟨a, mem_erase.2 ⟨ha, mem_univ a⟩⟩

private noncomputable def minRate [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k)
    (w : Fin k → ℝ) : ℝ :=
  (univ.erase μ.best).inf' (erase_nonempty μ.best) (μ.armRate w)

private lemma minRate_le [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k)
    (w : Fin k → ℝ) {a : Fin k} (ha : a ≠ μ.best) : μ.minRate w ≤ μ.armRate w a :=
  inf'_le _ (mem_erase.2 ⟨ha, mem_univ a⟩)

private lemma le_minRate [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k)
    (w : Fin k → ℝ) {x : ℝ} (h : ∀ a, a ≠ μ.best → x ≤ μ.armRate w a) : x ≤ μ.minRate w := by
  obtain ⟨a, ha, h'⟩ := exists_mem_eq_inf' (erase_nonempty μ.best) (μ.armRate w)
  rw [minRate, h']; exact h a (mem_erase.1 ha).1

private lemma lt_minRate [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k)
    (w : Fin k → ℝ) {x : ℝ} (h : ∀ a, a ≠ μ.best → x < μ.armRate w a) : x < μ.minRate w := by
  obtain ⟨a, ha, h'⟩ := exists_mem_eq_inf' (erase_nonempty μ.best) (μ.armRate w)
  rw [minRate, h']; exact h a (mem_erase.1 ha).1

private lemma minRate_eq_of_best_eq [Nontrivial (Fin k)] (ν : BernoulliIdentificationInstance k)
    (w : Fin k → ℝ) : ∀ b, ν.best = b → ν.minRate w = (univ.erase b).inf' (erase_nonempty b)
      (fun a => pairRate (ν.pr b) (ν.pr a) (w b) (w a)) := by
  intro b hb; subst hb; rfl

private lemma armRate_nonneg (μ : BernoulliIdentificationInstance k) {w : Fin k → ℝ}
    (hw : ∀ a, 0 ≤ w a) (a : Fin k) : 0 ≤ μ.armRate w a :=
  pairRate_nonneg (μ.pr_pos _) (μ.pr_lt_one _) (μ.pr_pos a) (μ.pr_lt_one a) (hw _) (hw a)

private lemma minRate_nonneg [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k)
    {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a) : 0 ≤ μ.minRate w :=
  le_minRate μ w fun a _ => armRate_nonneg μ hw a

private lemma armRate_le_cost (μ l : BernoulliIdentificationInstance k) (hl : l.best ≠ μ.best)
    {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a) :
    μ.armRate w l.best ≤ ∑ a, w a * kl (μ.pr a) (l.pr a) := by
  have hlt : l.pr μ.best < l.pr l.best := l.pr_lt_best hl.symm
  refine (pairRate_le_of_le (μ.pr_pos _) (μ.pr_lt_one _) (μ.pr_pos _) (μ.pr_lt_one _)
    (μ.pr_lt_best hl) (l.pr_pos _) (l.pr_lt_one _) hlt.le (hw _) (hw _)).trans ?_
  rw [← sum_pair (f := fun a => w a * kl (μ.pr a) (l.pr a)) hl.symm]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => mul_nonneg (hw a)
    (kl_nonneg (μ.pr_pos a) (μ.pr_lt_one a) (l.pr_pos a) (l.pr_lt_one a))

private lemma exists_alt_cost_lt (μ : BernoulliIdentificationInstance k) {w : Fin k → ℝ}
    (hw : ∀ a, 0 ≤ w a) {a : Fin k} (ha : a ≠ μ.best) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : BernoulliIdentificationInstance k, l.best ≠ μ.best ∧
      ∑ c, w c * kl (μ.pr c) (l.pr c) < μ.armRate w a + ε := by
  obtain ⟨z, hz0, hz1, hz⟩ := exists_pairRate_eq (μ.pr_pos μ.best) (μ.pr_lt_one μ.best)
    (μ.pr_pos a) (μ.pr_lt_one a) (hw μ.best) (hw a)
  obtain ⟨q0, hq0⟩ : ∃ q0 : Fin k → ℝ,
      q0 = fun c => if c = μ.best ∨ c = a then z else μ.pr c := ⟨_, rfl⟩
  have hq0i : ∀ c, 0 < q0 c ∧ q0 c < 1 := fun c => by
    rw [hq0]; dsimp only; split_ifs
    exacts [⟨hz0, hz1⟩, ⟨μ.pr_pos c, μ.pr_lt_one c⟩]
  have hbase : ∑ c, w c * kl (μ.pr c) (q0 c) = μ.armRate w a := by
    rw [armRate, hz, pairCost, sum_eq_add μ.best a ha.symm]
    · simp [hq0]
    · intro c _ hc
      simp [hq0, hc.1, hc.2, kl_self]
    · intro h; exact absurd (mem_univ _) h
    · intro h; exact absurd (mem_univ _) h
  obtain ⟨cs, hcs, hmax⟩ := (univ.erase μ.best).exists_max_image q0
    ⟨a, mem_erase.2 ⟨ha, mem_univ a⟩⟩
  have hcsb : cs ≠ μ.best := (mem_erase.1 hcs).1
  have hza : z ≤ q0 cs := by
    have h1 := hmax a (mem_erase.2 ⟨ha, mem_univ a⟩)
    have h2 : q0 a = z := by simp [hq0]
    rwa [h2] at h1
  obtain ⟨q, hq⟩ : ∃ q : ℝ → Fin k → ℝ, q = fun η c =>
      if c = μ.best then z - η else q0 c + η + (if c = cs then η else 0) := ⟨_, rfl⟩
  have hq_zero : ∀ c, q 0 c = q0 c := by
    intro c; rw [hq]; dsimp only; split_ifs with h1 h2
    · rw [h1]; simp [hq0]
    · simp
    · simp
  have hqc : ∀ c, Continuous fun η => q η c := by
    intro c; rw [hq]; dsimp only; split_ifs <;> fun_prop
  have hlim : ∀ c, Tendsto (fun η => q η c) (𝓝 0) (𝓝 (q0 c)) := by
    intro c; have := (hqc c).tendsto 0; simpa only [hq_zero] using this
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), (∀ c, 0 < q η c ∧ q η c < 1) ∧
      ∑ c, w c * kl (μ.pr c) (q η c) < μ.armRate w a + ε := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine (eventually_all.2 fun c => ?_).and ?_
    · exact (hlim c).eventually (Ioo_mem_nhds (hq0i c).1 (hq0i c).2)
    · have hcont : Tendsto (fun η => ∑ c, w c * kl (μ.pr c) (q η c)) (𝓝 0)
          (𝓝 (∑ c, w c * kl (μ.pr c) (q0 c))) :=
        tendsto_finsetSum _ fun c _ => tendsto_const_nhds.mul
          (tendsto_kl (μ.pr_pos c) (μ.pr_lt_one c) (hq0i c).1 (hq0i c).2 tendsto_const_nhds
            (hlim c))
      rw [hbase] at hcont
      exact hcont.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨η, ⟨hint, hlt⟩, hη⟩ := (hev.and self_mem_nhdsWithin).exists
  have hη' : (0 : ℝ) < η := hη
  have huniq : ∀ c, c ≠ cs → q η c < q η cs := by
    intro c hc
    rw [hq]; dsimp only
    by_cases hcb : c = μ.best
    · simp [hcb, hcsb]; linarith
    · have := hmax c (mem_erase.2 ⟨hcb, mem_univ c⟩)
      simp [hcb, hc, hcsb]; linarith
  exact ⟨mkInst (q η) hint cs huniq, hcsb, hlt⟩

private lemma objective_eq_minRate [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k)
    {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a) : μ.objective w = μ.minRate w := by
  have := exists_alt μ
  have hbdd : BddBelow (Set.range fun l : {l : BernoulliIdentificationInstance k //
      l.best ≠ μ.best} => ∑ a, w a * kl (μ.pr a) (l.1.pr a)) := ⟨0, by
    rintro _ ⟨l, rfl⟩
    exact sum_nonneg fun a _ => mul_nonneg (hw a)
      (kl_nonneg (μ.pr_pos a) (μ.pr_lt_one a) (l.1.pr_pos a) (l.1.pr_lt_one a))⟩
  apply le_antisymm
  · refine le_minRate μ w fun a ha => ?_
    by_contra hlt
    have hlt := not_le.1 hlt
    obtain ⟨l, hl, hcost⟩ := exists_alt_cost_lt μ hw ha (sub_pos.2 hlt)
    have := ciInf_le hbdd ⟨l, hl⟩
    change μ.objective w ≤ _ at this
    linarith
  · exact le_ciInf fun l => (minRate_le μ w l.2).trans (armRate_le_cost μ l.1 l.2 hw)

/-- **Pooled success probability of the best arm and another arm.** For an interior Bernoulli
instance $\mu$ with best arm $a^*$, sampling proportions $w$ and an arm $a$, the number
$(w_{a^*}\mu_{a^*}+w_a\mu_a)/(w_{a^*}+w_a)$ in $[0,1]$.

Scope: defined for every arm $a$, including $a^*$; it is $0$ when $w_{a^*}=w_a=0$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix A.1, the common value
$\lambda_1=\lambda_a$ minimizing the cost in the proof of Lemma 3 (publisher-PDF p. 17). -/
noncomputable def pooledMean (μ : BernoulliIdentificationInstance k) (w : PMF (Fin k))
    (a : Fin k) : unitInterval :=
  ⟨pooled (μ.pr μ.best) (μ.pr a) (weights w μ.best) (weights w a),
    pooled_mem_Icc (μ.prob _).2.1 (μ.prob _).2.2 (μ.prob _).2.1 (μ.prob _).2.2
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg⟩

private lemma coe_pooledMean_aux (μ : BernoulliIdentificationInstance k) (w : PMF (Fin k))
    (a : Fin k) : (μ.pooledMean w a : ℝ) =
      ((w μ.best).toReal * μ.prob μ.best + (w a).toReal * μ.prob a) /
        ((w μ.best).toReal + (w a).toReal) := rfl

/-- **Formula for the pooled success probability.** For an interior Bernoulli instance $\mu$ with
best arm $a^*$, sampling proportions $w$ and an arm $a$, the pooled success probability equals
$(w_{a^*}\mu_{a^*}+w_a\mu_a)/(w_{a^*}+w_a)$, read as $0$ when $w_{a^*}+w_a=0$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix A.1, proof of Lemma 3
(publisher-PDF p. 17). -/
theorem coe_pooledMean (μ : BernoulliIdentificationInstance k) (w : PMF (Fin k)) (a : Fin k) :
    (μ.pooledMean w a : ℝ) =
      ((w μ.best).toReal * μ.prob μ.best + (w a).toReal * μ.prob a) /
        ((w μ.best).toReal + (w a).toReal) :=
  coe_pooledMean_aux μ w a

private lemma pairTerm_eq (μ : BernoulliIdentificationInstance k) (w : PMF (Fin k))
    (a : Fin k) :
    w μ.best * binaryRelativeEntropy (μ.prob μ.best) (μ.pooledMean w a) +
      w a * binaryRelativeEntropy (μ.prob a) (μ.pooledMean w a) =
      ENNReal.ofReal (μ.armRate (weights w) a) := by
  have hs := (weights_mem w).1 μ.best
  have ht := (weights_mem w).1 a
  rcases (add_nonneg hs ht).eq_or_lt with h | hst
  · have h1 : weights w μ.best = 0 := by linarith
    have h2 : weights w a = 0 := by linarith
    have e1 : w μ.best = 0 := by rw [apply_eq_ofReal_weights, h1, ENNReal.ofReal_zero]
    have e2 : w a = 0 := by rw [apply_eq_ofReal_weights, h2, ENNReal.ofReal_zero]
    rw [e1, e2, armRate, h1, h2]
    simp [pairRate, pairCost]
  · obtain ⟨hm0, hm1⟩ := pooled_mem (μ.pr_pos μ.best) (μ.pr_lt_one _) (μ.pr_pos a)
      (μ.pr_lt_one a) hs ht hst
    have k1 : 0 ≤ kl (μ.prob μ.best) (μ.pooledMean w a) :=
      kl_nonneg (μ.pr_pos μ.best) (μ.pr_lt_one _) hm0 hm1
    have k2 : 0 ≤ kl (μ.prob a) (μ.pooledMean w a) := kl_nonneg (μ.pr_pos a) (μ.pr_lt_one _) hm0 hm1
    rw [bre_eq _ _ (μ.interior _) ⟨hm0, hm1⟩, bre_eq _ _ (μ.interior a) ⟨hm0, hm1⟩,
      apply_eq_ofReal_weights w μ.best, apply_eq_ofReal_weights w a,
      ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul ht,
      ← ENNReal.ofReal_add (mul_nonneg hs k1) (mul_nonneg ht k2)]
    rfl

private lemma allocationRate_eq_iInf_aux (μ : BernoulliIdentificationInstance k)
    (w : PMF (Fin k)) :
    μ.allocationRate w = ⨅ a : {a : Fin k // a ≠ μ.best},
      (w μ.best * binaryRelativeEntropy (μ.prob μ.best) (μ.pooledMean w a) +
        w a * binaryRelativeEntropy (μ.prob a) (μ.pooledMean w a)) := by
  rcases subsingleton_or_nontrivial (Fin k) with hk | hk
  · have : IsEmpty {a : Fin k // a ≠ μ.best} := ⟨fun a => a.2 (Subsingleton.elim _ _)⟩
    rw [allocationRate_eq_top, iInf_of_empty]
  · rw [allocationRate_eq_ofReal_objective, objective_eq_minRate μ (weights_mem w).1]
    simp_rw [pairTerm_eq]
    apply le_antisymm
    · exact le_iInf fun a => ENNReal.ofReal_le_ofReal (minRate_le μ _ a.2)
    · obtain ⟨a, ha, hmin⟩ := exists_mem_eq_inf' (erase_nonempty μ.best)
        (μ.armRate (weights w))
      rw [minRate, hmin]
      exact iInf_le (fun a : {a : Fin k // a ≠ μ.best} =>
        ENNReal.ofReal (μ.armRate (weights w) a)) ⟨a, (mem_erase.1 ha).1⟩

/-- **Reduction to pooled pairs of arms.** For every interior Bernoulli instance $\mu$ with a unique
best arm $a^*$ and all sampling proportions $w$, the information rate of $w$ is the infimum over
arms $a\ne a^*$ of $w_{a^*}\,d(\mu_{a^*},m_a)+w_a\,d(\mu_a,m_a)$, where $m_a$ is the pooled success
probability of $a^*$ and $a$ under $w$ and $d$ is binary relative entropy in nats; with a single arm
both sides are $+\infty$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Lemma 3, stated with the
function $I_\alpha$ of equation (3) (publisher-PDF p. 5), and its proof in Appendix A.1
(publisher-PDF p. 17); the source states it for one-parameter exponential families with the best arm
labelled first. -/
theorem allocationRate_eq_iInf_pooledMean (μ : BernoulliIdentificationInstance k)
    (w : PMF (Fin k)) :
    μ.allocationRate w = ⨅ a : {a : Fin k // a ≠ μ.best},
      (w μ.best * binaryRelativeEntropy (μ.prob μ.best) (μ.pooledMean w a) +
        w a * binaryRelativeEntropy (μ.prob a) (μ.pooledMean w a)) :=
  allocationRate_eq_iInf_aux μ w

/-! ### Structure of the optimum -/

private def IsOpt [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k)
    (w : Fin k → ℝ) : Prop :=
  w ∈ simplex k ∧ ∀ x ∈ simplex k, μ.minRate x ≤ μ.minRate w

private lemma neZero_of_nontrivial [Nontrivial (Fin k)] : NeZero k :=
  ⟨by have := two_le (k := k); omega⟩

private lemma minRate_pos_of_isOpt [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k)
    {w : Fin k → ℝ} (hw : μ.IsOpt w) : 0 < μ.minRate w := by
  have := neZero_of_nontrivial (k := k)
  have hk : (0 : ℝ) < 1 / k := one_div_pos.2 (Nat.cast_pos.2 (NeZero.pos k))
  refine (lt_minRate μ _ fun a ha => ?_).trans_le (hw.2 _ uniform_mem)
  exact pairRate_pos (μ.pr_pos _) (μ.pr_lt_one _) (μ.pr_pos a) (μ.pr_lt_one a)
    (μ.pr_lt_best ha).ne' hk hk

private lemma pos_of_isOpt [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k)
    {w : Fin k → ℝ} (hw : μ.IsOpt w) (a : Fin k) : 0 < w a := by
  have hV := minRate_pos_of_isOpt μ hw
  refine lt_of_le_of_ne (hw.1.1 a) fun h => ?_
  by_cases hab : a = μ.best
  · obtain ⟨c, hc⟩ := exists_ne μ.best
    rw [hab] at h
    have := minRate_le μ w hc
    rw [armRate, ← h, pairRate_zero_left (μ.pr_pos _) (μ.pr_lt_one _) (μ.pr_pos c)
      (μ.pr_lt_one c) (hw.1.1 c)] at this
    linarith
  · have := minRate_le μ w hab
    rw [armRate, ← h, pairRate_zero_right (μ.pr_pos _) (μ.pr_lt_one _) (μ.pr_pos a)
      (μ.pr_lt_one a) (hw.1.1 _)] at this
    linarith

/-- At an optimum every pooled pair attains the minimum (Lemma 4). -/
private lemma armRate_eq_of_isOpt [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k)
    {w : Fin k → ℝ} (hw : μ.IsOpt w) {c : Fin k} (hc : c ≠ μ.best) :
    μ.armRate w c = μ.minRate w := by
  refine le_antisymm ?_ (minRate_le μ w hc)
  by_contra hlt
  have hlt := not_le.1 hlt
  have hV := minRate_pos_of_isOpt μ hw
  have hpos := pos_of_isOpt μ hw
  have hR : 0 < μ.armRate w c := hV.trans hlt
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (μ.armRate w c - μ.minRate w) / (2 * μ.armRate w c) :=
    ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact div_pos (sub_pos.2 hlt) (by linarith)
  have hθR : θ * μ.armRate w c = (μ.armRate w c - μ.minRate w) / 2 := by
    rw [hθ, div_mul_eq_mul_div, mul_div_mul_right _ _ hR.ne']
  have hθ1 : θ < 1 := by nlinarith
  have hθV : μ.minRate w < (1 - θ) * μ.armRate w c := by nlinarith
  obtain ⟨w', hw'⟩ : ∃ w' : Fin k → ℝ, w' = fun a =>
      w a + (if a = μ.best then θ * w c else 0) - (if a = c then θ * w c else 0) := ⟨_, rfl⟩
  have hwb : w' μ.best = w μ.best + θ * w c := by
    rw [hw']; simp [hc.symm]
  have hwc : w' c = (1 - θ) * w c := by
    rw [hw']; simp [hc]; ring
  have hwa : ∀ a, a ≠ μ.best → a ≠ c → w' a = w a := by
    intro a h1 h2; rw [hw']; simp [h1, h2]
  have hmem : w' ∈ simplex k := by
    refine ⟨fun a => ?_, ?_⟩
    · by_cases h1 : a = μ.best
      · rw [h1, hwb]; nlinarith [hw.1.1 μ.best, hpos c]
      · by_cases h2 : a = c
        · rw [h2, hwc]; exact mul_nonneg (by linarith) (hw.1.1 c)
        · rw [hwa a h1 h2]; exact hw.1.1 a
    · rw [hw']; simp [sum_sub_distrib, sum_add_distrib, hw.1.2]
  have hgt : μ.minRate w < μ.minRate w' := by
    refine lt_minRate μ w' fun a ha => ?_
    by_cases hac : a = c
    · rw [hac]
      have hconc := pairRate_add_le (μ.pr_pos μ.best) (μ.pr_lt_one _) (μ.pr_pos c)
        (μ.pr_lt_one c) (hw.1.1 μ.best) (hw.1.1 c) (add_nonneg (hw.1.1 μ.best) (hw.1.1 c)) le_rfl
        (by linarith : (0 : ℝ) ≤ 1 - θ) hθ0.le
      rw [pairRate_zero_right (μ.pr_pos μ.best) (μ.pr_lt_one μ.best) (μ.pr_pos c)
        (μ.pr_lt_one c) (add_nonneg (hw.1.1 μ.best) (hw.1.1 c)), mul_zero, add_zero,
        add_zero] at hconc
      have e1 : (1 - θ) * w μ.best + θ * (w μ.best + w c) = w' μ.best := by rw [hwb]; ring
      rw [e1, ← hwc] at hconc
      exact hθV.trans_le hconc
    · have hb := μ.pr_lt_best ha
      calc μ.minRate w ≤ μ.armRate w a := minRate_le μ w ha
        _ < μ.armRate w' a := by
          rw [armRate, armRate, hwa a ha hac, hwb]
          exact pairRate_lt_pairRate_add (μ.pr_pos _) (μ.pr_lt_one _) (μ.pr_pos a)
            (μ.pr_lt_one a) hb.ne' (hw.1.1 _) (hpos a) (mul_pos hθ0 (hpos c))
  exact absurd (hw.2 w' hmem) (not_le.2 hgt)

private lemma eq_of_isOpt [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k)
    {w w' : Fin k → ℝ} (hw : μ.IsOpt w) (hw' : μ.IsOpt w') : w = w' := by
  obtain ⟨u, hu⟩ : ∃ u : Fin k → ℝ, u = fun a => (1 / 2 : ℝ) * w a + (1 / 2) * w' a :=
    ⟨_, rfl⟩
  have hua : ∀ a, u a = (1 / 2 : ℝ) * w a + (1 / 2) * w' a := fun a => by rw [hu]
  have humem : u ∈ simplex k := by
    refine ⟨fun a => by rw [hua]; nlinarith [hw.1.1 a, hw'.1.1 a], ?_⟩
    simp only [hua, sum_add_distrib, ← mul_sum, hw.1.2, hw'.1.2]
    norm_num
  have heq : μ.minRate w = μ.minRate w' := le_antisymm (hw'.2 w hw.1) (hw.2 w' hw'.1)
  have hconc : ∀ a, (1 / 2) * μ.armRate w a + (1 / 2) * μ.armRate w' a ≤ μ.armRate u a :=
    fun a => by
      have := pairRate_add_le (μ.pr_pos μ.best) (μ.pr_lt_one μ.best) (μ.pr_pos a)
        (μ.pr_lt_one a) (hw.1.1 μ.best) (hw.1.1 a) (hw'.1.1 μ.best) (hw'.1.1 a)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simpa only [armRate, hua] using this
  have huopt : μ.IsOpt u := by
    refine ⟨humem, fun x hx => (hw.2 x hx).trans (le_minRate μ u fun a ha => ?_)⟩
    have := hconc a
    have h3 := minRate_le μ w ha
    have h4 := minRate_le μ w' ha
    linarith
  have hprop : ∀ a, w μ.best * w' a = w' μ.best * w a := by
    intro a
    by_cases ha : a = μ.best
    · rw [ha, mul_comm]
    · have h1 := armRate_eq_of_isOpt μ huopt ha
      have h2 := hw.2 u humem
      have h3 := minRate_le μ w ha
      have h4 := minRate_le μ w' ha
      have h5 := hconc a
      have heq2 : μ.armRate u a = (1 / 2) * μ.armRate w a + (1 / 2) * μ.armRate w' a := by
        linarith
      exact mul_eq_of_pairRate_add_eq (α := 1 / 2) (β := 1 / 2) (μ.pr_pos μ.best)
        (μ.pr_lt_one μ.best) (μ.pr_pos a) (μ.pr_lt_one a) (μ.pr_lt_best ha).ne'
        (pos_of_isOpt μ hw μ.best) (pos_of_isOpt μ hw a) (pos_of_isOpt μ hw' μ.best)
        (pos_of_isOpt μ hw' a) (by norm_num) (by norm_num)
        (by simpa only [armRate, hua] using heq2)
  have hsum : w μ.best = w' μ.best := by
    have := sum_congr rfl (fun a (_ : a ∈ univ) => hprop a)
    rw [← mul_sum, ← mul_sum, hw.1.2, hw'.1.2, mul_one, mul_one] at this
    exact this
  funext a
  have := hprop a
  rw [hsum] at this
  exact (mul_left_cancel₀ (pos_of_isOpt μ hw' μ.best).ne' this).symm

private lemma isOpt_of_eq_iSup [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k)
    {v : PMF (Fin k)} (hv : μ.allocationRate v = ⨆ v', μ.allocationRate v') :
    μ.IsOpt (weights v) := by
  refine ⟨weights_mem v, fun x hx => ?_⟩
  have h := le_iSup (fun v' => μ.allocationRate v') (ofWeights x hx)
  rw [← hv, allocationRate_eq_ofReal_objective, allocationRate_eq_ofReal_objective,
    weights_ofWeights, objective_eq_minRate μ hx.1,
    objective_eq_minRate μ (weights_mem v).1] at h
  exact (ENNReal.ofReal_le_ofReal_iff (minRate_nonneg μ (weights_mem v).1)).1 h

private lemma pmf_apply_eq_one [Subsingleton (Fin k)] (u : PMF (Fin k)) (a : Fin k) :
    u a = 1 := by
  have := u.tsum_coe
  rwa [tsum_fintype, sum_eq_single a (fun b _ hb => absurd (Subsingleton.elim b a) hb)
    (fun h => absurd (mem_univ a) h)] at this

private lemma eq_optimalAllocation_aux (μ : BernoulliIdentificationInstance k)
    {w : PMF (Fin k)} (hw : μ.allocationRate w = ⨆ v, μ.allocationRate v) :
    w = μ.optimalAllocation := by
  rcases subsingleton_or_nontrivial (Fin k) with hk | hk
  · ext a; rw [pmf_apply_eq_one, pmf_apply_eq_one]
  · exact eq_of_weights_eq (eq_of_isOpt μ (isOpt_of_eq_iSup μ hw)
      (isOpt_of_eq_iSup μ μ.allocationRate_optimalAllocation))

/-- **Uniqueness of the optimal proportions.** For every interior Bernoulli instance $\mu$ with a
unique best arm, any sampling proportions $w$ whose information rate equals the supremum of the
information rate over all sampling proportions satisfy $w=w^*(\mu)$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Theorem 5, which gives
$w^*(\mu)$ by a formula involving the unique solution of an equation (publisher-PDF p. 5), and its
proof in Appendix A.2 (publisher-PDF pp. 17–18); the source does not state the uniqueness of the
maximizer as a separate result. -/
theorem eq_optimalAllocation (μ : BernoulliIdentificationInstance k) {w : PMF (Fin k)}
    (hw : μ.allocationRate w = ⨆ v, μ.allocationRate v) : w = μ.optimalAllocation :=
  eq_optimalAllocation_aux μ hw

private lemma optimalAllocation_pos_aux (μ : BernoulliIdentificationInstance k) (a : Fin k) :
    0 < μ.optimalAllocation a := by
  rcases subsingleton_or_nontrivial (Fin k) with hk | hk
  · rw [pmf_apply_eq_one]; exact zero_lt_one
  · rw [apply_eq_ofReal_weights]
    exact ENNReal.ofReal_pos.2
      (pos_of_isOpt μ (isOpt_of_eq_iSup μ μ.allocationRate_optimalAllocation) a)

/-- **Every arm has a positive optimal proportion.** For every interior Bernoulli instance $\mu$
with a unique best arm and every arm $a$, $w^*_a(\mu)>0$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Proposition 6, first statement
(publisher-PDF p. 6), and its proof in Appendix A.3 (publisher-PDF p. 19). -/
theorem optimalAllocation_pos (μ : BernoulliIdentificationInstance k) (a : Fin k) :
    0 < μ.optimalAllocation a :=
  optimalAllocation_pos_aux μ a

private lemma pooled_optimalAllocation_aux (μ : BernoulliIdentificationInstance k) {a : Fin k}
    (ha : a ≠ μ.best) :
    μ.optimalAllocation μ.best *
        binaryRelativeEntropy (μ.prob μ.best) (μ.pooledMean μ.optimalAllocation a) +
      μ.optimalAllocation a *
        binaryRelativeEntropy (μ.prob a) (μ.pooledMean μ.optimalAllocation a) =
      ⨆ v, μ.allocationRate v := by
  have : Nontrivial (Fin k) := ⟨⟨a, μ.best, ha⟩⟩
  rw [pairTerm_eq, armRate_eq_of_isOpt μ (isOpt_of_eq_iSup μ μ.allocationRate_optimalAllocation)
    ha, ← objective_eq_minRate μ (weights_mem _).1, ← allocationRate_eq_ofReal_objective,
    allocationRate_optimalAllocation]

/-- **Pooled pairs are balanced at the optimum.** For an interior Bernoulli instance $\mu$ with best
arm $a^*$ and every arm $a\ne a^*$, the value $w^*_{a^*}\,d(\mu_{a^*},m_a)+w^*_a\,d(\mu_a,m_a)$
equals the supremum of the information rate over all sampling proportions, where $w^*=w^*(\mu)$,
$m_a$ is the pooled success probability of $a^*$ and $a$ under $w^*$, and $d$ is binary relative
entropy in nats.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Lemma 4 (publisher-PDF p. 5) and
its proof in Appendix A.2 (publisher-PDF p. 18). -/
theorem pooled_optimalAllocation_eq_iSup (μ : BernoulliIdentificationInstance k) {a : Fin k}
    (ha : a ≠ μ.best) :
    μ.optimalAllocation μ.best *
        binaryRelativeEntropy (μ.prob μ.best) (μ.pooledMean μ.optimalAllocation a) +
      μ.optimalAllocation a *
        binaryRelativeEntropy (μ.prob a) (μ.pooledMean μ.optimalAllocation a) =
      ⨆ v, μ.allocationRate v :=
  pooled_optimalAllocation_aux μ ha

/-- **Characteristic time from the optimal proportions.** For every interior Bernoulli instance
$\mu$ with a unique best arm, $T^*(\mu)$ is the reciprocal, in $[0,+\infty]$, of the information
rate of $w^*(\mu)$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), equation (1) and the ensuing
definition of $w^*(\mu)$ as a maximizer (both on publisher-PDF p. 4). -/
theorem characteristicTime_eq_inv_allocationRate_optimalAllocation
    (μ : BernoulliIdentificationInstance k) :
    μ.characteristicTime = (μ.allocationRate μ.optimalAllocation)⁻¹ := by
  rw [characteristicTime_eq_inv_iSup_allocationRate, allocationRate_optimalAllocation]

private lemma characteristicTime_ne_top_aux (μ : BernoulliIdentificationInstance k) :
    μ.characteristicTime ≠ ⊤ := by
  rw [characteristicTime_eq_inv_allocationRate_optimalAllocation, ENNReal.inv_ne_top]
  rcases subsingleton_or_nontrivial (Fin k) with hk | hk
  · rw [allocationRate_eq_top]; exact ENNReal.top_ne_zero
  · rw [allocationRate_eq_ofReal_objective, objective_eq_minRate μ (weights_mem _).1]
    exact (ENNReal.ofReal_pos.2 (minRate_pos_of_isOpt μ
      (isOpt_of_eq_iSup μ μ.allocationRate_optimalAllocation))).ne'

/-- **The characteristic time is finite.** For every interior Bernoulli instance $\mu$ with a unique
best arm, with any number of arms, $T^*(\mu)<+\infty$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), equation (1) (publisher-PDF
p. 4); the source does not state finiteness separately. -/
theorem characteristicTime_ne_top (μ : BernoulliIdentificationInstance k) :
    μ.characteristicTime ≠ ⊤ :=
  characteristicTime_ne_top_aux μ

private lemma characteristicTime_pos_aux [Nontrivial (Fin k)]
    (μ : BernoulliIdentificationInstance k) : 0 < μ.characteristicTime := by
  rw [characteristicTime_eq_inv_allocationRate_optimalAllocation, ENNReal.inv_pos,
    allocationRate_eq_ofReal_objective]
  exact ENNReal.ofReal_ne_top

/-- **The characteristic time is positive.** For every interior Bernoulli instance $\mu$ with a
unique best arm and at least two arms, $T^*(\mu)>0$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), equation (1) (publisher-PDF
p. 4); the source does not state positivity separately. -/
theorem characteristicTime_pos [Nontrivial (Fin k)] (μ : BernoulliIdentificationInstance k) :
    0 < μ.characteristicTime :=
  characteristicTime_pos_aux μ

/-! ### Continuity of the optimal proportions -/

private lemma tendsto_pr {ι : Type*} {L : Filter ι} {μs : ι → BernoulliIdentificationInstance k}
    {μ : BernoulliIdentificationInstance k} (h : Tendsto (fun i => (μs i).prob) L (𝓝 μ.prob))
    (c : Fin k) : Tendsto (fun i => (μs i).pr c) L (𝓝 (μ.pr c)) :=
  (continuous_subtype_val.tendsto _).comp (((continuous_apply c).tendsto _).comp h)

private lemma eventually_best_eq {ι : Type*} {L : Filter ι}
    {μs : ι → BernoulliIdentificationInstance k} {μ : BernoulliIdentificationInstance k}
    (h : Tendsto (fun i => (μs i).prob) L (𝓝 μ.prob)) : ∀ᶠ i in L, (μs i).best = μ.best := by
  have hlt : ∀ᶠ i in L, ∀ c, c ≠ μ.best → (μs i).pr c < (μs i).pr μ.best := by
    refine eventually_all.2 fun c => ?_
    by_cases hc : c = μ.best
    · exact Eventually.of_forall fun i h' => absurd hc h'
    · exact ((tendsto_pr h c).eventually_lt (tendsto_pr h μ.best) (μ.pr_lt_best hc)).mono
        fun i hi _ => hi
  filter_upwards [hlt] with i hi
  by_contra hne
  exact lt_asymm ((μs i).pr_lt_best (Ne.symm hne)) (hi _ hne)

private lemma tendsto_weights_optimalAllocation [Nontrivial (Fin k)] {ι : Type*} {L : Filter ι}
    {μs : ι → BernoulliIdentificationInstance k} {μ : BernoulliIdentificationInstance k}
    (h : Tendsto (fun i => (μs i).prob) L (𝓝 μ.prob)) :
    Tendsto (fun i => weights (μs i).optimalAllocation) L (𝓝 (weights μ.optimalAllocation)) := by
  have hopt : ∀ ν : BernoulliIdentificationInstance k, ν.IsOpt (weights ν.optimalAllocation) :=
    fun ν => isOpt_of_eq_iSup ν ν.allocationRate_optimalAllocation
  have hbest := eventually_best_eq h
  have hWpos := pos_of_isOpt μ (hopt μ)
  refine isCompact_simplex.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun i => weights_mem _) fun x hx hcl => ?_
  refine eq_of_isOpt μ ⟨hx, fun y hy => ((hopt μ).2 y hy).trans ?_⟩ (hopt μ)
  refine le_minRate μ x fun c hc => ?_
  obtain ⟨z, hz0, hz1, hz⟩ := exists_pairRate_eq (μ.pr_pos μ.best) (μ.pr_lt_one _)
    (μ.pr_pos c) (μ.pr_lt_one c) (hx.1 _) (hx.1 c)
  rw [armRate, hz]
  obtain ⟨U, hUL, hU⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hpU : ∀ c, Tendsto (fun i => (μs i).pr c) U (𝓝 (μ.pr c)) :=
    fun c => (tendsto_pr h c).mono_left hUL
  have hcoord : ∀ a, Tendsto (fun i => weights (μs i).optimalAllocation a) U (𝓝 (x a)) :=
    fun a => ((continuous_apply a).tendsto x).comp hU
  have h1 := tendsto_pairCost (z := z) (μ.pr_pos μ.best) (μ.pr_lt_one _) (μ.pr_pos c)
    (μ.pr_lt_one c) hz0 hz1 (hpU μ.best) (hpU c) (hcoord μ.best) (hcoord c)
  have h2 : Tendsto (fun i => (μs i).minRate (weights μ.optimalAllocation)) U
      (𝓝 (μ.minRate (weights μ.optimalAllocation))) := by
    refine Tendsto.congr' ?_ (Tendsto.finset_inf'_nhds_apply (erase_nonempty μ.best)
      fun a _ => tendsto_pairRate (μ.pr_pos _) (μ.pr_lt_one _) (μ.pr_pos a) (μ.pr_lt_one a)
        (hWpos μ.best).le (hWpos a).le (by linarith [hWpos μ.best, hWpos a]) (hpU μ.best)
        (hpU a))
    filter_upwards [hUL hbest] with i hi
    exact (minRate_eq_of_best_eq (μs i) _ μ.best hi).symm
  refine le_of_tendsto_of_tendsto h2 h1 ?_
  filter_upwards [hUL hbest] with i hi
  have hci : c ≠ (μs i).best := fun e => hc (e.trans hi)
  calc (μs i).minRate (weights μ.optimalAllocation)
      ≤ (μs i).minRate (weights (μs i).optimalAllocation) :=
        (hopt (μs i)).2 _ (weights_mem _)
    _ ≤ (μs i).armRate (weights (μs i).optimalAllocation) c := minRate_le _ _ hci
    _ ≤ _ := by
      rw [armRate, hi]
      exact pairRate_le_pairCost ((μs i).pr_pos _) ((μs i).pr_lt_one _) ((μs i).pr_pos c)
        ((μs i).pr_lt_one c) hz0 hz1 ((weights_mem _).1 _) ((weights_mem _).1 c)

private lemma tendsto_optimalAllocation_aux {ι : Type*} {L : Filter ι}
    {μs : ι → BernoulliIdentificationInstance k} {μ : BernoulliIdentificationInstance k}
    (h : Tendsto (fun i => (μs i).prob) L (𝓝 μ.prob)) (a : Fin k) :
    Tendsto (fun i => (μs i).optimalAllocation a) L (𝓝 (μ.optimalAllocation a)) := by
  rcases subsingleton_or_nontrivial (Fin k) with hk | hk
  · simp only [pmf_apply_eq_one]; exact tendsto_const_nhds
  · have := (ENNReal.continuous_ofReal.tendsto _).comp
      (((continuous_apply a).tendsto _).comp (tendsto_weights_optimalAllocation h))
    simpa only [Function.comp_def, ← apply_eq_ofReal_weights] using this

/-- **Continuity of the optimal proportions.** Let interior Bernoulli instances $\mu_i$ with unique
best arms, indexed along a filter, have success probabilities converging arm by arm to those of an
interior instance $\mu$ with a unique best arm. Then $w^*_a(\mu_i)$ converges to $w^*_a(\mu)$ for
every arm $a$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th
Annual Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49
(2016), 998–1027; PMLR lists no DOI;
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Proposition 6, second statement
(publisher-PDF p. 6), and its proof in Appendix A.3 (publisher-PDF p. 19). -/
theorem tendsto_optimalAllocation {ι : Type*} {L : Filter ι}
    {μs : ι → BernoulliIdentificationInstance k} {μ : BernoulliIdentificationInstance k}
    (h : Tendsto (fun i => (μs i).prob) L (𝓝 μ.prob)) (a : Fin k) :
    Tendsto (fun i => (μs i).optimalAllocation a) L (𝓝 (μ.optimalAllocation a)) :=
  tendsto_optimalAllocation_aux h a

end BernoulliIdentificationInstance

end Cslib.MachineLearning.Bandit
