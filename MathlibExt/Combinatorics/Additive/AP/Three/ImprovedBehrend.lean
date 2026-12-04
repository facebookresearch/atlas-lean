/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The improved Behrend bound for three-term arithmetic progressions

Elsholtz, Hunter, Proske and Sauermann, *Improving Behrend's construction: Sets without
arithmetic progressions in integers and over finite fields*, [arXiv:2406.12290v1](https://arxiv.org/abs/2406.12290v1), Theorem 1.1.

The proof is copied from the repository's formalization of Theorem 1.1 in
`FormalizedPapers/Combinatorics/ElsholtzHunterProskeSauermann2024/ImprovedBehrend/IntegerBound.lean`.
It uses the paper's polygon and energy inequality with a radix-power torus embedding.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Set

/-- The Roth number of the closed natural interval `[1, N]` is the Roth number of
`Finset.range N`. -/
public theorem addRothNumber_Icc_one (N : ℕ) : addRothNumber (Finset.Icc 1 N) = rothNumberNat N := by
  have hh : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hh, addRothNumber_Ico]
  simp

namespace ImprovedBehrend

private def Block (e : ℝ) (p : ℝ × ℝ) : Prop :=
  (1 / 2 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧
    2 / 3 < p.1 + p.2 ∧ p.1 + p.2 ≤ 7 / 6) ∨
  (1 / 2 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 / 2 ∧
    7 / 6 + e ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 17 / 12) ∨
  (0 ≤ p.1 ∧ p.1 < 1 / 2 ∧ 1 / 2 ≤ p.2 ∧ p.2 < 1 ∧
    7 / 6 + e ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 17 / 12 ∧
    3 / 2 + e ≤ 2 * p.1 + p.2)

private noncomputable def corr (t : ℝ) : ℝ :=
  if t < 1 / 2 then t ^ 2 else (t - 1 / 2) ^ 2

private noncomputable def energy (w : ℝ) (p : ℝ × ℝ) : ℝ :=
  w * (p.1 + p.2) ^ 2 + 6 * corr p.1

private lemma block_bounds {e : ℝ} (he : 0 < e) {p : ℝ × ℝ} (hp : Block e p) :
    0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧
    2 / 3 < p.1 + p.2 ∧ p.1 + p.2 ≤ 17 / 12 := by
  rcases hp with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ | ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ | ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩
  all_goals exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma block_not_low {e : ℝ} {p : ℝ × ℝ} (hp : Block e p) :
    1 / 2 ≤ p.1 ∨ 1 / 2 ≤ p.2 := by
  rcases hp with h | h | h
  · exact Or.inl h.1
  · exact Or.inl h.1
  · exact Or.inr h.2.2.1

private lemma block_high {e : ℝ} {p : ℝ × ℝ} (hp : Block e p)
    (h₁ : 1 / 2 ≤ p.1) (h₂ : 1 / 2 ≤ p.2) : p.1 + p.2 ≤ 7 / 6 := by
  rcases hp with h | h | h
  · exact h.2.2.2.2.2
  · linarith [h.2.2.2.1]
  · linarith [h.2.1]

private lemma block_pair_sum {e : ℝ} (he : 0 < e) {p r : ℝ × ℝ}
    (hp : Block e p) (hr : Block e r) (h : p.1 + r.1 < 1) :
    11 / 6 < p.1 + p.2 + (r.1 + r.2) := by
  have hp' := (block_bounds he hp).2.2.2.2.1
  have hr' := (block_bounds he hr).2.2.2.2.1
  rcases hp with hp | hp | hp
  · rcases hr with hr | hr | hr
    · linarith [hp.1, hr.1]
    · linarith [hp.1, hr.1]
    · linarith [hr.2.2.2.2.1]
  · rcases hr with hr | hr | hr
    · linarith [hp.1, hr.1]
    · linarith [hp.1, hr.1]
    · linarith [hr.2.2.2.2.1]
  · linarith [hp.2.2.2.2.1]

private lemma corr_bounds {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    0 ≤ corr t ∧ corr t ≤ 1 / 4 := by
  unfold corr
  split_ifs with h
  · constructor
    · positivity
    · nlinarith [mul_nonneg ht (show 0 ≤ 1 / 2 - t by linarith)]
  · constructor
    · positivity
    · nlinarith [mul_nonneg (show 0 ≤ t - 1 / 2 by linarith)
        (show 0 ≤ 1 - t by linarith)]

private lemma block_corr {e : ℝ} (he : 0 < e) {p : ℝ × ℝ} (hp : Block e p) :
    (p.1 - 1 / 2) ^ 2 ≤ corr p.1 := by
  unfold corr
  split_ifs with h
  · rcases hp with hp | hp | hp
    · linarith [hp.1]
    · linarith [hp.1]
    · nlinarith [hp.2.2.2.1, hp.2.2.2.2.2.2]
  · rfl

private lemma carry_bounds {a b c : ℝ} {k : ℤ}
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1)
    (hc : 0 ≤ c) (hc' : c < 1) (hk : 2 * b = a + c + k) :
    -1 ≤ k ∧ k ≤ 1 := by
  have h₁ : (-2 : ℝ) < (k : ℝ) := by linarith
  have h₂ : (k : ℝ) < 2 := by linarith
  have h₁' : (-2 : ℤ) < k := by exact_mod_cast h₁
  have h₂' : k < (2 : ℤ) := by exact_mod_cast h₂
  omega

private lemma block_mid_sum {e : ℝ} (he : 0 < e) {x y z : ℝ × ℝ}
    (hx : Block e x) (hy : Block e y) (hz : Block e z)
    {k l : ℤ} (h₁ : 2 * y.1 = x.1 + z.1 + k)
    (h₂ : 2 * y.2 = x.2 + z.2 + l) :
    y.1 + y.2 = (x.1 + x.2 + (z.1 + z.2)) / 2 ∨
    y.1 + y.2 = (x.1 + x.2 + (z.1 + z.2)) / 2 - 1 / 2 := by
  obtain ⟨hx₀, hx₁, hx₂, hx₃, hx₄, hx₅⟩ := block_bounds he hx
  obtain ⟨hy₀, hy₁, hy₂, hy₃, hy₄, hy₅⟩ := block_bounds he hy
  obtain ⟨hz₀, hz₁, hz₂, hz₃, hz₄, hz₅⟩ := block_bounds he hz
  obtain ⟨hk₀, hk₁⟩ := carry_bounds hx₀ hx₁ hy₀ hy₁ hz₀ hz₁ h₁
  obtain ⟨hl₀, hl₁⟩ := carry_bounds hx₂ hx₃ hy₂ hy₃ hz₂ hz₃ h₂
  have hlow : -1 ≤ k + l := by
    by_contra h
    have hk : k = -1 := by omega
    have hl : l = -1 := by omega
    rw [hk] at h₁
    rw [hl] at h₂
    norm_num at h₁ h₂
    rcases block_not_low hy with h | h <;> linarith
  have hhigh : k + l ≤ 0 := by
    by_contra h
    have hk : 0 ≤ k := by omega
    have hl : 0 ≤ l := by omega
    have hkl : (1 : ℝ) ≤ (k : ℝ) + (l : ℝ) := by exact_mod_cast (show 1 ≤ k + l by omega)
    have hxz : 1 ≤ x.1 + z.1 := by
      by_contra hh
      have hh' := block_pair_sum he hx hz (lt_of_not_ge hh)
      linarith
    have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hl' : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hkz : k = 0 := by
      have : (k : ℝ) < 1 := by linarith
      have : k < 1 := by exact_mod_cast this
      omega
    have hlz : l = 1 := by omega
    rw [hkz] at h₁
    rw [hlz] at h₂
    norm_num at h₁ h₂
    have hh := block_high hy (by linarith) (by linarith)
    linarith
  have hh : k + l = 0 ∨ k + l = -1 := by omega
  rcases hh with hh | hh
  · left
    have hh' : (k : ℝ) + (l : ℝ) = 0 := by exact_mod_cast hh
    linarith
  · right
    have hh' : (k : ℝ) + (l : ℝ) = -1 := by exact_mod_cast hh
    linarith

private lemma corr_half_period {s t : ℝ} {k : ℤ}
    (hs : 0 ≤ s) (hs' : s < 1) (ht : 0 ≤ t) (ht' : t < 1)
    (h : 2 * s = 2 * t + k) : corr s = corr t := by
  obtain ⟨hk, hk'⟩ := carry_bounds ht ht' hs hs' ht ht' (by linarith)
  interval_cases k <;> norm_num at h
  all_goals unfold corr
  all_goals split_ifs <;> nlinarith

private lemma block_close {e : ℝ} {x z : ℝ × ℝ} (hx : Block e x) (hz : Block e z)
    (h : |x.1 + x.2 - (z.1 + z.2)| < e)
    (hh : 1 / 2 ≤ x.1 ∨ 1 / 2 ≤ z.1) : 1 ≤ x.1 + z.1 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  rcases hx with hx | hx | hx <;> rcases hz with hz | hz | hz
  all_goals rcases hx with ⟨hx₁, hx₂, hx₃, hx₄, hx₅, hx₆⟩
  all_goals rcases hz with ⟨hz₁, hz₂, hz₃, hz₄, hz₅, hz₆⟩
  all_goals try linarith
  rcases hh with hh | hh <;> linarith

private lemma block_corr_mid {e : ℝ} (he : 0 < e) {x y z : ℝ × ℝ}
    (hx : Block e x) (hy : Block e y) (hz : Block e z)
    (hclose : |x.1 + x.2 - (z.1 + z.2)| < e)
    {k : ℤ} (hk : 2 * y.1 = x.1 + z.1 + k) :
    2 * corr y.1 + (x.1 - z.1) ^ 2 / 2 ≤ corr x.1 + corr z.1 := by
  have hx' := block_bounds he hx
  have hy' := block_bounds he hy
  have hz' := block_bounds he hz
  have hmid : corr y.1 = corr ((x.1 + z.1) / 2) :=
    corr_half_period (k := k) hy'.1 hy'.2.1 (by linarith [hx'.1, hz'.1])
      (by linarith [hx'.2.1, hz'.2.1]) (by linarith)
  rw [hmid]
  by_cases hh : 1 / 2 ≤ x.1 ∨ 1 / 2 ≤ z.1
  · have hsum := block_close hx hz hclose hh
    have hc₁ := block_corr he hx
    have hc₂ := block_corr he hz
    rw [corr, ite_eq_right (by linarith : ¬(x.1 + z.1) / 2 < 1 / 2)]
    nlinarith
  · have hxlow : x.1 < 1 / 2 := lt_of_not_ge (fun h => hh (Or.inl h))
    have hzlow : z.1 < 1 / 2 := lt_of_not_ge (fun h => hh (Or.inr h))
    simp only [corr, ite_eq_left hxlow, ite_eq_left hzlow,
      ite_eq_left (show (x.1 + z.1) / 2 < 1 / 2 by linarith)]
    ring_nf
    rfl

private lemma energy_bounds {e w : ℝ} (he : 0 < e) (hw : 0 ≤ w)
    {p : ℝ × ℝ} (hp : Block e p) : 0 ≤ energy w p ∧ energy w p ≤ 4 * w + 2 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := block_bounds he hp
  obtain ⟨hg₀, hg₁⟩ := corr_bounds h₀ h₁
  have hs : (p.1 + p.2) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (p.1 + p.2)]
  have hh := mul_le_mul_of_nonneg_left hs hw
  unfold energy
  constructor
  · positivity
  · linarith

private lemma square_distance_le_one {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) : (a - b) ^ 2 ≤ 1 := by
  have h : -1 ≤ a - b ∧ a - b ≤ 1 := by constructor <;> linarith
  nlinarith [mul_nonneg (show 0 ≤ 1 - (a - b) by linarith)
    (show 0 ≤ 1 + (a - b) by linarith)]

private lemma energy_algebra {a b c u v w X Y Z : ℝ}
    (hw : 4 ≤ w)
    (heq : a ^ 2 + b ^ 2 = 2 * c ^ 2 + (a - b) ^ 2 / 2)
    (hs : a - b = u + v)
    (hc : 2 * Y + u ^ 2 / 2 ≤ X + Z) :
    2 * (w * c ^ 2 + 6 * Y) + u ^ 2 + v ^ 2 ≤
      (w * a ^ 2 + 6 * X) + (w * b ^ 2 + 6 * Z) := by
  have hsq := mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg (a - b))
  have hh : w * a ^ 2 + w * b ^ 2 = 2 * w * c ^ 2 + w * (a - b) ^ 2 / 2 := by
    nlinarith only [congrArg (fun t : ℝ => w * t) heq]
  have hs' : (a - b) ^ 2 = (u + v) ^ 2 := congrArg (fun t : ℝ => t ^ 2) hs
  nlinarith only [hc, hh, hsq, hs', sq_nonneg (v + 2 * u)]

private lemma block_energy {e w : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (hw : 24 ≤ w) (hwe : 24 ≤ w * e ^ 2)
    {x y z : ℝ × ℝ} (hx : Block e x) (hy : Block e y) (hz : Block e z)
    {k l : ℤ} (h₁ : 2 * y.1 = x.1 + z.1 + k)
    (h₂ : 2 * y.2 = x.2 + z.2 + l) :
    2 * energy w y + (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 ≤
      energy w x + energy w z := by
  have hx' := block_bounds he hx
  have hy' := block_bounds he hy
  have hz' := block_bounds he hz
  obtain ⟨hgx₀, hgx₁⟩ := corr_bounds hx'.1 hx'.2.1
  obtain ⟨hgy₀, hgy₁⟩ := corr_bounds hy'.1 hy'.2.1
  obtain ⟨hgz₀, hgz₁⟩ := corr_bounds hz'.1 hz'.2.1
  have hd₁ := square_distance_le_one hx'.1 hx'.2.1.le hz'.1 hz'.2.1.le
  have hd₂ := square_distance_le_one hx'.2.2.1 hx'.2.2.2.1.le hz'.2.2.1 hz'.2.2.2.1.le
  have hw₀ : 0 ≤ w := by linarith
  have hlarge : 2 * (y.1 + y.2) ^ 2 + e ^ 2 / 2 ≤
      (x.1 + x.2) ^ 2 + (z.1 + z.2) ^ 2 →
      2 * energy w y + (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2 ≤
        energy w x + energy w z := by
    intro h
    have hh := mul_le_mul_of_nonneg_left h hw₀
    unfold energy
    nlinarith only [hh, hwe, hgx₀, hgz₀, hgy₁, hd₁, hd₂]
  rcases block_mid_sum he hx hy hz h₁ h₂ with hmid | hmid
  · by_cases hclose : |x.1 + x.2 - (z.1 + z.2)| < e
    · have hc := block_corr_mid he hx hy hz hclose h₁
      have heq : (x.1 + x.2) ^ 2 + (z.1 + z.2) ^ 2 =
          2 * (y.1 + y.2) ^ 2 + (x.1 + x.2 - (z.1 + z.2)) ^ 2 / 2 := by
        rw [hmid]
        ring
      unfold energy
      apply energy_algebra (by linarith) heq (by ring) hc
    · apply hlarge
      have hsq : e ^ 2 ≤ (x.1 + x.2 - (z.1 + z.2)) ^ 2 :=
        (sq_le_sq₀ he.le (abs_nonneg _)).mpr (le_of_not_gt hclose) |>.trans_eq (sq_abs _)
      rw [hmid]
      nlinarith only [hsq]
  · apply hlarge
    have hpos : 0 ≤ y.1 + y.2 := by linarith [hy'.1, hy'.2.2.1]
    have he2 : e ^ 2 ≤ 1 := by nlinarith only [he, he']
    nlinarith only [hpos, hmid, he2, sq_nonneg (x.1 + x.2 - (z.1 + z.2))]

private def strip (a b c d s t : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun x => c * x + d) (fun x => s * x + t) (Ioo a b)

private lemma strip_measurable (a b c d s t : ℝ) : MeasurableSet (strip a b c d s t) := by
  exact measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioo

private lemma affine_integral (a b c d : ℝ) (hab : a ≤ b) :
    (∫ x in Ioo a b, c * x + d) = c * (b ^ 2 - a ^ 2) / 2 + d * (b - a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private lemma strip_volume_lower (a b c d s t : ℝ) (hab : a ≤ b) :
    ENNReal.ofReal ((s - c) * (b ^ 2 - a ^ 2) / 2 + (t - d) * (b - a)) ≤
      volume (strip a b c d s t) := by
  have hi : IntegrableOn (fun x : ℝ => (s - c) * x + (t - d)) (Ioo a b) :=
    (by fun_prop : Continuous (fun x : ℝ => (s - c) * x + (t - d))).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have him := hi.pos_part
  have hle := integral_mono hi him (fun x => le_max_left _ _)
  rw [affine_integral a b (s - c) (t - d) hab] at hle
  apply (ENNReal.ofReal_le_ofReal hle).trans
  rw [ofReal_integral_eq_lintegral_ofReal him (ae_of_all _ (fun _ => le_max_right _ _))]
  change _ ≤ (volume.prod volume) (regionBetween _ _ _)
  rw [volume_regionBetween_eq_lintegral' (by fun_prop) (by fun_prop)
    measurableSet_Ioo]
  apply le_of_eq
  apply lintegral_congr
  intro x
  simp only [Pi.sub_apply, ENNReal.ofReal_max, ENNReal.ofReal_zero]
  rw [max_eq_left (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal _ from bot_le)]
  congr 1
  ring

private noncomputable def piece (e : ℝ) (i : Fin 7) : Set (ℝ × ℝ) :=
  ![strip (1 / 2) (2 / 3) (-1) (2 / 3) (-1) (7 / 6),
    strip (2 / 3) 1 0 0 (-1) (7 / 6),
    strip (2 / 3) (11 / 12) (-1) (7 / 6 + e) 0 (1 / 2),
    strip (11 / 12) 1 (-1) (7 / 6 + e) (-1) (17 / 12),
    strip (1 / 4) (1 / 3) (-2) (3 / 2 + e) 0 1,
    strip (1 / 3) (5 / 12) (-1) (7 / 6 + e) 0 1,
    strip (5 / 12) (1 / 2) (-1) (7 / 6 + e) (-1) (17 / 12)] i

private lemma piece_measurable (e : ℝ) (i : Fin 7) : MeasurableSet (piece e i) := by
  fin_cases i <;> exact strip_measurable _ _ _ _ _ _

private lemma piece_mem {e : ℝ} (he : 0 < e) (i : Fin 7) {p : ℝ × ℝ}
    (hp : p ∈ piece e i) : Block e p := by
  fin_cases i
  all_goals simp only [piece, strip,
    regionBetween, Set.mem_Ioo, neg_mul, one_mul, zero_mul, zero_add] at hp
  · left; exact ⟨by linarith [hp.1.1], by linarith [hp.1.2], by linarith [hp.2.1, hp.1.2],
      by linarith [hp.2.2, hp.1.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩
  · left; exact ⟨by linarith [hp.1.1], hp.1.2, hp.2.1.le,
      by linarith [hp.2.2, hp.1.1], by linarith [hp.1.1, hp.2.1], by linarith [hp.2.2]⟩
  · right; left
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.2], by linarith [hp.2.1, hp.1.2],
      hp.2.2, by linarith [hp.2.1], by linarith [hp.2.2, hp.1.2]⟩
  · right; left
    exact ⟨by linarith [hp.1.1], hp.1.2, by linarith [hp.2.1, hp.1.2],
      by linarith [hp.2.2, hp.1.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩
  · right; right
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.2], by linarith [hp.2.1, hp.1.2],
      hp.2.2, by linarith [hp.2.1, hp.1.2], by linarith [hp.2.2, hp.1.2],
      by linarith [hp.2.1]⟩
  · right; right
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.2], by linarith [hp.2.1, hp.1.2],
      hp.2.2, by linarith [hp.2.1], by linarith [hp.2.2, hp.1.2],
      by linarith [hp.2.1, hp.1.1]⟩
  · right; right
    exact ⟨by linarith [hp.1.1], hp.1.2, by linarith [hp.2.1, hp.1.2],
      by linarith [hp.2.2, hp.1.1], by linarith [hp.2.1], by linarith [hp.2.2],
      by linarith [hp.2.1, hp.1.1]⟩

private lemma piece_disjoint (e : ℝ) (he : 0 < e) :
    Pairwise (fun i j => Disjoint (piece e i) (piece e j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hi hj
  fin_cases i <;> fin_cases j
  all_goals try exact hij rfl
  all_goals simp only [piece, strip, regionBetween,
    Set.mem_Ioo, neg_mul, one_mul, zero_mul, zero_add] at hi hj
  all_goals rcases hi with ⟨⟨hi₁, hi₂⟩, hi₃, hi₄⟩
  all_goals rcases hj with ⟨⟨hj₁, hj₂⟩, hj₃, hj₄⟩
  all_goals linarith

private lemma block_measurable (e : ℝ) : MeasurableSet {p | Block e p} := by
  unfold Block
  measurability

private lemma block_finite {e : ℝ} (he : 0 < e) : volume {p | Block e p} ≠ ∞ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono (show {p | Block e p} ⊆ Icc (0, 0) (1, 1) from ?_))
    (isCompact_Icc.measure_lt_top)
  intro p hp
  have h := block_bounds he hp
  exact ⟨⟨h.1, h.2.2.1⟩, ⟨h.2.1.le, h.2.2.2.1.le⟩⟩

private noncomputable def pieceArea (e : ℝ) (i : Fin 7) : ℝ :=
  ![1 / 12, 1 / 9, 1 / 32 - e / 4, 1 / 48 - e / 12,
    1 / 144 - e / 12, 5 / 288 - e / 12, 1 / 48 - e / 12] i

private lemma piece_area (e : ℝ) (he : 0 < e) (i : Fin 7) :
    pieceArea e i ≤ volume.real (piece e i) := by
  have hf : volume (piece e i) ≠ ∞ :=
    measure_ne_top_of_subset (fun _ hp => piece_mem he i hp) (block_finite he)
  apply ENNReal.ofReal_le_iff_le_toReal hf |>.mp
  fin_cases i
  all_goals dsimp [pieceArea, piece]
  · convert strip_volume_lower (1 / 2) (2 / 3) (-1) (2 / 3) (-1) (7 / 6) (by norm_num) using 1
    congr 1
    ring
  · convert strip_volume_lower (2 / 3) 1 0 0 (-1) (7 / 6) (by norm_num) using 1
    congr 1
    ring
  · convert strip_volume_lower (2 / 3) (11 / 12) (-1) (7 / 6 + e) 0 (1 / 2) (by norm_num) using 1
    congr 1
    ring
  · convert strip_volume_lower (11 / 12) 1 (-1) (7 / 6 + e) (-1) (17 / 12) (by norm_num) using 1
    congr 1
    ring
  · convert strip_volume_lower (1 / 4) (1 / 3) (-2) (3 / 2 + e) 0 1 (by norm_num) using 1
    congr 1
    ring
  · convert strip_volume_lower (1 / 3) (5 / 12) (-1) (7 / 6 + e) 0 1 (by norm_num) using 1
    congr 1
    ring
  · convert strip_volume_lower (5 / 12) (1 / 2) (-1) (7 / 6 + e) (-1) (17 / 12) (by norm_num) using 1
    congr 1
    ring

private lemma block_area {e : ℝ} (he : 0 < e) :
    7 / 24 - e ≤ volume.real {p | Block e p} := by
  have hh : (∑ i : Fin 7, volume.real (piece e i)) =
      volume.real (⋃ i : Fin 7, piece e i) :=
    (measureReal_iUnion_fintype (piece_disjoint e he) (piece_measurable e)
      (fun i => measure_ne_top_of_subset (fun _ hp => piece_mem he i hp) (block_finite he))).symm
  have hm : volume.real (⋃ i : Fin 7, piece e i) ≤ volume.real {p | Block e p} := by
    apply measureReal_mono _ (block_finite he)
    intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact piece_mem he i hi
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => piece_area e he i)
  rw [hh] at hl
  have hs : (∑ i : Fin 7, pieceArea e i) = 7 / 24 - 7 * e / 12 := by
    simp [Fin.sum_univ_succ, pieceArea]
    ring
  rw [hs] at hl
  linarith

private noncomputable def repr (x : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 x

private lemma repr_coe {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : repr (x : UnitAddCircle) = x := by
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (by simpa using hx))

private lemma coe_repr (x : UnitAddCircle) : ((repr x : ℝ) : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

private lemma repr_measurable : Measurable repr :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

private lemma repr_preserving : MeasurePreserving repr volume (volume.restrict (Ico (0 : ℝ) 1)) := by
  have hmk : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ico (0 : ℝ) 1)) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa using UnitAddCircle.measurePreserving_mk 0
  refine ⟨repr_measurable, ?_⟩
  rw [← hmk.map_eq, Measure.map_map repr_measurable AddCircle.measurable_mk']
  have hh : repr ∘ ((↑) : ℝ → UnitAddCircle) =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact repr_coe hx
  rw [Measure.map_congr hh, Measure.map_id]

private theorem circle_probability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp⟩

attribute [local instance] circle_probability

private abbrev Torus (d : ℕ) := Fin d → UnitAddCircle × UnitAddCircle

private lemma torus_translation (d : ℕ) (v : Torus d) :
    MeasurePreserving (fun a : Torus d => a + v) volume volume := by
  exact measurePreserving_pi (fun _ => volume) (fun _ => volume)
    (fun i => (measurePreserving_add_right volume (v i).1).prod
      (measurePreserving_add_right volume (v i).2))

private def circleBlock (e : ℝ) : Set (UnitAddCircle × UnitAddCircle) :=
  {p | Block e (repr p.1, repr p.2)}

private lemma circleBlock_measurable (e : ℝ) : MeasurableSet (circleBlock e) :=
  (repr_measurable.comp measurable_fst).prodMk (repr_measurable.comp measurable_snd)
    (block_measurable e)

private lemma circleBlock_area {e : ℝ} (he : 0 < e) :
    7 / 24 - e ≤ volume.real (circleBlock e) := by
  have hmp := repr_preserving.prod repr_preserving
  have hh := hmp.measure_preimage (block_measurable e).nullMeasurableSet
  have hsub : {p | Block e p} ⊆ (Ico (0 : ℝ) 1) ×ˢ (Ico (0 : ℝ) 1) := by
    intro p hp
    have h := block_bounds he hp
    exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩
  rw [Measure.prod_restrict, Measure.restrict_apply (block_measurable e),
    Set.inter_eq_left.mpr hsub] at hh
  change volume (circleBlock e) = volume {p | Block e p} at hh
  simpa only [Measure.real, hh] using block_area he

private def torusBlock (d : ℕ) (e : ℝ) : Set (Torus d) := univ.pi (fun _ => circleBlock e)

private lemma torusBlock_measurable (d : ℕ) (e : ℝ) : MeasurableSet (torusBlock d e) :=
  MeasurableSet.univ_pi (fun _ => circleBlock_measurable e)

private lemma torusBlock_area (d : ℕ) {e : ℝ} (he : 0 < e) (he' : e ≤ 7 / 24) :
    (7 / 24 - e) ^ d ≤ volume.real (torusBlock d e) := by
  have hh : volume.real (torusBlock d e) = (volume.real (circleBlock e)) ^ d := by
    simp only [torusBlock, Measure.real, volume_pi_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [hh]
  exact pow_le_pow_left₀ (by linarith) (circleBlock_area he) d

private lemma translate_average (d N : ℕ) (u : ℕ → Torus d) {e : ℝ}
    (he : 0 < e) (he' : e ≤ 7 / 24) :
    ∃ a : Torus d, (N : ℝ) * (7 / 24 - e) ^ d ≤
      (letI := Classical.propDecidable
       ((Finset.range N).filter (fun x => a + u x ∈ torusBlock d e)).card : ℕ) := by
  classical
  let f : Torus d → ℝ := (torusBlock d e).indicator 1
  have hf : Integrable f := (integrable_const 1).indicator (torusBlock_measurable d e)
  have hfi (x : ℕ) : Integrable (fun a => f (a + u x)) := by
    exact (torus_translation d (u x)).integrable_comp hf.aestronglyMeasurable |>.mpr hf
  have hit (x : ℕ) : (∫ a : Torus d, f (a + u x)) = ∫ a : Torus d, f a :=
    (torus_translation d (u x)).integral_comp (MeasurableEquiv.addRight (u x)).measurableEmbedding f
  have hi : (∫ a : Torus d, ∑ x ∈ Finset.range N, f (a + u x)) =
      (N : ℝ) * volume.real (torusBlock d e) := by
    rw [integral_finsetSum _ (fun x _ => hfi x)]
    simp only [hit, f, integral_indicator_one (torusBlock_measurable d e),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨a, ha⟩ := exists_integral_le (integrable_finsetSum _ (fun x _ => hfi x))
  refine ⟨a, ?_⟩
  rw [hi] at ha
  have hc : (∑ x ∈ Finset.range N, f (a + u x)) =
      (((Finset.range N).filter (fun x => a + u x ∈ torusBlock d e)).card : ℝ) := by
    simp [f, Set.indicator, Finset.sum_boole]
  rw [hc] at ha
  exact (mul_le_mul_of_nonneg_left (torusBlock_area d he he') (Nat.cast_nonneg N)).trans ha

private lemma circle_integer {s t : ℝ} (h : (s : UnitAddCircle) = (t : UnitAddCircle)) :
    ∃ k : ℤ, s = t + k := by
  have hh : ((s - t : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hh
  refine ⟨k, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  linarith

private lemma repr_mid {x y z : UnitAddCircle} (h : x + z = y + y) :
    ∃ k : ℤ, 2 * repr y = repr x + repr z + k := by
  apply circle_integer
  simp only [two_mul, AddCircle.coe_add, coe_repr]
  exact h.symm

private noncomputable def embedding (d m x : ℕ) : Torus d := fun i =>
  (((x : ℝ) / (m : ℝ) ^ (2 * i.val + 1) : ℝ),
   ((x : ℝ) / (m : ℝ) ^ (2 * i.val + 2) : ℝ))

private lemma embedding_add (d m x z : ℕ) :
    embedding d m (x + z) = embedding d m x + embedding d m z := by
  funext i
  apply Prod.ext <;> simp [embedding, Nat.cast_add, add_div]

private lemma embed_mid (d m : ℕ) (a : Torus d) {x y z : ℕ} (h : x + z = y + y) :
    (a + embedding d m x) + (a + embedding d m z) =
      (a + embedding d m y) + (a + embedding d m y) := by
  have hh := congrArg (embedding d m) h
  rw [embedding_add, embedding_add] at hh
  calc
    _ = (a + a) + (embedding d m x + embedding d m z) := by abel
    _ = _ := by rw [hh]; abel

private lemma integer_small {k : ℤ} (h : |(k : ℝ)| < 1) : k = 0 := by
  have hh : |k| < (1 : ℤ) := by exact_mod_cast h
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hh
  omega

private lemma rational_separation {m v : ℕ} (hm : 0 < m) (hv : ¬m ∣ v)
    {s t : UnitAddCircle} (h : s - t = ((v : ℝ) / m : ℝ)) :
    (1 : ℝ) / m ≤ |repr s - repr t| := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have heq : (((repr s - repr t) : ℝ) : UnitAddCircle) = ((v : ℝ) / m : ℝ) := by
    simpa only [AddCircle.coe_sub, coe_repr] using h
  obtain ⟨k, hk⟩ := circle_integer heq
  have heq' : (m : ℝ) * (repr s - repr t) = (v : ℝ) + (m : ℝ) * (k : ℝ) := by
    rw [hk]
    field_simp
  by_contra hh
  have hh' : |(m : ℝ) * (repr s - repr t)| < 1 := by
    rw [abs_mul, abs_of_pos hmR]
    have hh' := (lt_div_iff₀ hmR).mp (lt_of_not_ge hh)
    nlinarith only [hh']
  rw [heq'] at hh'
  have hz : (v : ℤ) + (m : ℤ) * k = 0 := integer_small (by exact_mod_cast hh')
  apply hv
  have hd : (m : ℤ) ∣ (v : ℤ) := ⟨-k, by linarith⟩
  exact_mod_cast hd

private lemma power_factor_index {m D t : ℕ} (hm : 2 ≤ m) (ht : 0 < t) (ht' : t < m ^ D) :
    ∃ k v : ℕ, k < D ∧ ¬m ∣ v ∧ t = m ^ k * v := by
  obtain ⟨k, v, hv, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (ne_of_gt ht) m (by omega)
  refine ⟨k, v, ?_, hv, heq⟩
  have hv₀ : 0 < v := by
    by_contra hh
    have : v = 0 := by omega
    simp [this] at hv
  have hpow : m ^ k ≤ t := by
    rw [heq]
    exact Nat.le_mul_of_pos_right _ hv₀
  have hh : m ^ k < m ^ D := hpow.trans_lt ht'
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp hh

private lemma embedding_difference (d m x z : ℕ) (hxz : z ≤ x) (i : Fin d) :
    (embedding d m x i).1 - (embedding d m z i).1 =
        (((x - z : ℕ) : ℝ) / (m : ℝ) ^ (2 * i.val + 1) : ℝ) ∧
    (embedding d m x i).2 - (embedding d m z i).2 =
        (((x - z : ℕ) : ℝ) / (m : ℝ) ^ (2 * i.val + 2) : ℝ) := by
  constructor <;> simp only [embedding, Nat.cast_sub hxz, sub_div, AddCircle.coe_sub]

private lemma factor_div {m k v : ℕ} (hm : 0 < m) :
    ((m ^ k * v : ℕ) : ℝ) / (m : ℝ) ^ (k + 1) = (v : ℝ) / m := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  push_cast
  rw [pow_succ]
  field_simp

private lemma embedding_separated {d m N : ℕ} (hm : 2 ≤ m) (hN : N ≤ m ^ (2 * d))
    (a : Torus d) {x z : ℕ} (hx : x < N) (hzx : z < x) :
    ∃ i : Fin d,
      (1 : ℝ) / m ≤ |repr ((a + embedding d m x) i).1 - repr ((a + embedding d m z) i).1| ∨
      (1 : ℝ) / m ≤ |repr ((a + embedding d m x) i).2 - repr ((a + embedding d m z) i).2| := by
  obtain ⟨k, v, hk, hv, heq⟩ := power_factor_index hm (Nat.sub_pos_of_lt hzx)
    ((Nat.sub_le x z).trans_lt (hx.trans_le hN))
  let i : Fin d := ⟨k / 2, by omega⟩
  have hm₀ : 0 < m := by omega
  have hdiv := factor_div (k := k) (v := v) hm₀
  refine ⟨i, ?_⟩
  have hh := embedding_difference d m x z hzx.le i
  have hk2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk2 with hk2 | hk2
  · left
    apply rational_separation (by omega) hv
    have hki : 2 * i.val + 1 = k + 1 := by dsimp [i]; omega
    simpa only [Pi.add_apply, Prod.fst_add, add_sub_add_left_eq_sub, hki, heq, hdiv]
      using hh.1
  · right
    apply rational_separation (by omega) hv
    have hki : 2 * i.val + 2 = k + 1 := by dsimp [i]; omega
    simpa only [Pi.add_apply, Prod.snd_add, add_sub_add_left_eq_sub, hki, heq, hdiv]
      using hh.2

private noncomputable def totalEnergy (d : ℕ) (w : ℝ) (x : Torus d) : ℝ :=
  ∑ i : Fin d, energy w (repr (x i).1, repr (x i).2)

private lemma totalEnergy_bounds {d : ℕ} {w e : ℝ} (he : 0 < e) (hw : 0 ≤ w)
    {x : Torus d} (hx : x ∈ torusBlock d e) :
    0 ≤ totalEnergy d w x ∧ totalEnergy d w x ≤ (d : ℝ) * (4 * w + 2) := by
  have hb (i : Fin d) := energy_bounds he hw (hx i (Set.mem_univ _))
  constructor
  · exact Finset.sum_nonneg (fun i _ => (hb i).1)
  · simpa only [totalEnergy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).2)

private lemma totalEnergy_gap {d : ℕ} {e w : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (hw : 24 ≤ w) (hwe : 24 ≤ w * e ^ 2) {x y z : Torus d}
    (hx : x ∈ torusBlock d e) (hy : y ∈ torusBlock d e) (hz : z ∈ torusBlock d e)
    (h : x + z = y + y) (i : Fin d) :
    2 * totalEnergy d w y +
        (repr (x i).1 - repr (z i).1) ^ 2 + (repr (x i).2 - repr (z i).2) ^ 2 ≤
      totalEnergy d w x + totalEnergy d w z := by
  have hb (j : Fin d) :
      2 * energy w (repr (y j).1, repr (y j).2) +
        (repr (x j).1 - repr (z j).1) ^ 2 + (repr (x j).2 - repr (z j).2) ^ 2 ≤
      energy w (repr (x j).1, repr (x j).2) + energy w (repr (z j).1, repr (z j).2) := by
    have hj := congrFun h j
    obtain ⟨k, hk⟩ := repr_mid (congrArg Prod.fst hj)
    obtain ⟨l, hl⟩ := repr_mid (congrArg Prod.snd hj)
    have hxj : Block e (repr (x j).1, repr (x j).2) := hx j (Set.mem_univ _)
    have hyj : Block e (repr (y j).1, repr (y j).2) := hy j (Set.mem_univ _)
    have hzj : Block e (repr (z j).1, repr (z j).2) := hz j (Set.mem_univ _)
    exact block_energy (x := (repr (x j).1, repr (x j).2)) (y := (repr (y j).1, repr (y j).2))
      (z := (repr (z j).1, repr (z j).2)) he he' hw hwe hxj hyj hzj hk hl
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  have hsingle : (repr (x i).1 - repr (z i).1) ^ 2 + (repr (x i).2 - repr (z i).2) ^ 2 ≤
      ∑ j : Fin d, ((repr (x j).1 - repr (z j).1) ^ 2 + (repr (x j).2 - repr (z j).2) ^ 2) :=
    Finset.single_le_sum (fun j _ => add_nonneg
      (sq_nonneg (repr (x j).1 - repr (z j).1))
      (sq_nonneg (repr (x j).2 - repr (z j).2))) (Finset.mem_univ i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum hsingle
  unfold totalEnergy
  linarith only [hsum, hsingle]

private lemma separated_square {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : (1 : ℝ) / m ≤ |u|) :
    1 ≤ (m : ℝ) ^ 2 * u ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hh : 1 ≤ (m : ℝ) * |u| := by simpa only [mul_comm] using (div_le_iff₀ hmR).mp hu
  have hh' := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (m : ℝ) * |u|) |>.mpr hh
  simpa [mul_pow, sq_abs] using hh'

private lemma slice_free {d m N : ℕ} (hm : 2 ≤ m) (hN : N ≤ m ^ (2 * d))
    {w e : ℝ} (he : 0 < e) (he' : e ≤ 1) (hw : 24 ≤ w) (hwe : 24 ≤ w * e ^ 2)
    (a : Torus d) (j : ℕ) (A : Finset ℕ)
    (hA : ∀ x ∈ A, x < N ∧ a + embedding d m x ∈ torusBlock d e ∧
      ⌊2 * (m : ℝ) ^ 2 * totalEnergy d w (a + embedding d m x)⌋₊ = j) :
    ThreeAPFree (A : Set ℕ) := by
  rw [threeAPFree_iff_eq_right]
  intro x hx y hy z hz hxyz
  have hm₀ : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm₀
  have hw₀ : 0 ≤ w := by linarith
  have hx' := hA x hx
  have hy' := hA y hy
  have hz' := hA z hz
  have hf (t : ℕ) (ht : t ∈ A) :
      (j : ℝ) ≤ 2 * (m : ℝ) ^ 2 * totalEnergy d w (a + embedding d m t) ∧
      2 * (m : ℝ) ^ 2 * totalEnergy d w (a + embedding d m t) < j + 1 := by
    have he₀ := (totalEnergy_bounds he hw₀ (hA t ht).2.1).1
    have hf₀ := Nat.floor_le (show 0 ≤ 2 * (m : ℝ) ^ 2 * totalEnergy d w (a + embedding d m t) by positivity)
    have hf₁ := Nat.lt_floor_add_one (2 * (m : ℝ) ^ 2 * totalEnergy d w (a + embedding d m t))
    rw [(hA t ht).2.2] at hf₀ hf₁
    exact ⟨hf₀, hf₁⟩
  have hfx := hf x hx
  have hfy := hf y hy
  have hfz := hf z hz
  have hmid := embed_mid d m a hxyz
  have hsep (i : Fin d) :
      (m : ℝ) ^ 2 * ((repr ((a + embedding d m x) i).1 - repr ((a + embedding d m z) i).1) ^ 2 +
        (repr ((a + embedding d m x) i).2 - repr ((a + embedding d m z) i).2) ^ 2) < 1 := by
    have hg := totalEnergy_gap he he' hw hwe hx'.2.1 hy'.2.1 hz'.2.1 hmid i
    have hg' := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * (m : ℝ) ^ 2 by positivity)
    nlinarith only [hg', hfx.2, hfy.1, hfz.2]
  rcases lt_trichotomy z x with hlt | heq | hgt
  · obtain ⟨i, hi | hi⟩ := embedding_separated hm hN a hx'.1 hlt
    · have hh := separated_square hm₀ hi
      have hs := mul_nonneg (sq_nonneg (m : ℝ))
        (sq_nonneg (repr ((a + embedding d m x) i).2 - repr ((a + embedding d m z) i).2))
      nlinarith only [hsep i, hh, hs]
    · have hh := separated_square hm₀ hi
      have hs := mul_nonneg (sq_nonneg (m : ℝ))
        (sq_nonneg (repr ((a + embedding d m x) i).1 - repr ((a + embedding d m z) i).1))
      nlinarith only [hsep i, hh, hs]
  · exact heq.symm
  · obtain ⟨i, hi | hi⟩ := embedding_separated hm hN a hz'.1 hgt
    · rw [abs_sub_comm] at hi
      have hh := separated_square hm₀ hi
      have hs := mul_nonneg (sq_nonneg (m : ℝ))
        (sq_nonneg (repr ((a + embedding d m x) i).2 - repr ((a + embedding d m z) i).2))
      nlinarith only [hsep i, hh, hs]
    · rw [abs_sub_comm] at hi
      have hh := separated_square hm₀ hi
      have hs := mul_nonneg (sq_nonneg (m : ℝ))
        (sq_nonneg (repr ((a + embedding d m x) i).1 - repr ((a + embedding d m z) i).1))
      nlinarith only [hsep i, hh, hs]

private lemma finite_bound {d m N B : ℕ} (hm : 2 ≤ m) (hN : N ≤ m ^ (2 * d))
    {w e : ℝ} (he : 0 < e) (he' : e ≤ 7 / 24) (hw : 24 ≤ w) (hwe : 24 ≤ w * e ^ 2)
    (hB : (d : ℝ) * (4 * w + 2) ≤ B) :
    (N : ℝ) * (7 / 24 - e) ^ d / (2 * (m : ℝ) ^ 2 * B + 1) ≤ rothNumberNat N := by
  classical
  obtain ⟨a, ha⟩ := translate_average d N (embedding d m) he he'
  let s := (Finset.range N).filter (fun x => a + embedding d m x ∈ torusBlock d e)
  let F := fun x => ⌊2 * (m : ℝ) ^ 2 * totalEnergy d w (a + embedding d m x)⌋₊
  let K := 2 * m ^ 2 * B + 1
  have hK : 0 < K := by dsimp [K]; omega
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hmaps : ∀ x ∈ s, F x ∈ Finset.range K := by
    intro x hx
    have hxx := (Finset.mem_filter.mp hx).2
    have hb := (totalEnergy_bounds he (by linarith : 0 ≤ w) hxx).2.trans hB
    have hbr : 2 * (m : ℝ) ^ 2 * totalEnergy d w (a + embedding d m x) ≤ (2 * m ^ 2 * B : ℕ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le hbr))
  have hp : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK⟩
  obtain ⟨j, hj, hcard⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (M := ℝ) hmaps hp (b := (s.card : ℝ) / K) (by
      simp only [Finset.card_range, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hKR.ne'] )
  have hfree : ThreeAPFree ((s.filter (fun x => F x = j)) : Set ℕ) := by
    apply slice_free hm hN he (by linarith) hw hwe a j
    intro x hx
    obtain ⟨hx, hF⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxN, hxB⟩ := Finset.mem_filter.mp hx
    exact ⟨Finset.mem_range.mp hxN, hxB, hF⟩
  have hr := hfree.le_rothNumberNat (s.filter (fun x => F x = j))
    (fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) rfl
  have hrR : (((s.filter (fun x => F x = j)).card : ℕ) : ℝ) ≤ rothNumberNat N := by exact_mod_cast hr
  have ha' : (N : ℝ) * (7 / 24 - e) ^ d ≤ s.card := ha
  have hh := (div_le_div_of_nonneg_right ha' hKR.le).trans (hcard.trans hrR)
  simpa only [K, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hh

private lemma rounded_radix {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d) :
    ∃ m : ℕ, 2 ≤ m ∧ N ≤ m ^ (2 * d) ∧
      (m : ℝ) ^ 2 ≤ 4 * Real.exp (Real.log N / d) := by
  have hNR : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let u := Real.log N / (2 * d)
  have hu : 0 < u := div_pos (Real.log_pos hNR) (by positivity)
  let m := ⌈Real.exp u⌉₊
  have hm : 2 ≤ m := Nat.add_one_le_ceil_iff.mpr (by simpa using Real.one_lt_exp_iff.mpr hu)
  have hpow : (Real.exp u) ^ (2 * d) = (N : ℝ) := by
    rw [← Real.exp_nat_mul]
    have hh : ((2 * d : ℕ) : ℝ) * u = Real.log N := by
      dsimp [u]
      push_cast
      field_simp
    rw [hh, Real.exp_log (by linarith)]
  have hNpow : N ≤ m ^ (2 * d) := by
    have hh := pow_le_pow_left₀ (Real.exp_pos u).le (Nat.le_ceil (Real.exp u)) (2 * d)
    rw [hpow] at hh
    exact_mod_cast hh
  have hmupper : (m : ℝ) ≤ 2 * Real.exp u := by
    have hc := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have hone := (Real.one_le_exp_iff.mpr hu.le)
    dsimp [m]
    linarith
  have hm_sq : (m : ℝ) ^ 2 ≤ 4 * (Real.exp u) ^ 2 := by
    nlinarith only [sq_le_sq₀ (Nat.cast_nonneg m) (by positivity : 0 ≤ 2 * Real.exp u) |>.mpr hmupper]
  have heq : (Real.exp u) ^ 2 = Real.exp (Real.log N / d) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [u]
    ring
  exact ⟨m, hm, hNpow, heq ▸ hm_sq⟩

private lemma rounded_dimension {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) :
    ∃ d : ℕ, 0 < d ∧
      a * d + Real.log N / d ≤ 2 * Real.sqrt a * Real.sqrt (Real.log N) + a ∧
      (d : ℝ) + 1 ≤ (1 / Real.sqrt a + 2) * (Real.sqrt (Real.log N) + 1) := by
  let b := Real.sqrt a
  let s := Real.sqrt (Real.log N)
  have hb : 0 < b := Real.sqrt_pos.mpr ha
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hs : 0 < s := Real.sqrt_pos.mpr hL
  have hb_sq : b ^ 2 = a := Real.sq_sqrt ha.le
  have hs_sq : s ^ 2 = Real.log N := Real.sq_sqrt hL.le
  let d := ⌈s / b⌉₊
  have hd : 0 < d := Nat.ceil_pos.mpr (div_pos hs hb)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdlo : s ≤ (d : ℝ) * b := (div_le_iff₀ hb).mp (Nat.le_ceil (s / b))
  have hdhi : (d : ℝ) * b < s + b := by
    have hh := Nat.ceil_lt_add_one (div_pos hs hb).le
    have hh' := mul_lt_mul_of_pos_right hh hb
    dsimp [d]
    field_simp at hh'
    nlinarith only [hh']
  have had : a * d ≤ b * s + a := by
    nlinarith only [mul_le_mul_of_nonneg_left hdhi.le hb.le, hb_sq]
  have hLd : Real.log N / d ≤ b * s := by
    rw [div_le_iff₀ hdR]
    nlinarith only [mul_le_mul_of_nonneg_right hdlo hs.le, hs_sq]
  refine ⟨d, hd, ?_, ?_⟩
  · change a * d + Real.log N / d ≤ 2 * b * s + a
    linarith
  · have hh := Nat.ceil_lt_add_one (div_pos hs hb).le
    change (d : ℝ) + 1 ≤ (1 / b + 2) * (s + 1)
    have hpos : 0 ≤ 1 / b := by positivity
    dsimp [d]
    have hratio : s / b = s * (1 / b) := by ring
    rw [hratio] at hh ⊢
    nlinarith only [hh, hpos, hs.le]

private lemma slice_denominator {m d : ℕ} (hm : 2 ≤ m) {w : ℝ} (hw : 0 ≤ w) :
    2 * (m : ℝ) ^ 2 * (⌈(d : ℝ) * (4 * w + 2)⌉₊ : ℕ) + 1 ≤
      (m : ℝ) ^ 2 * (8 * w + 7) * (d + 1) := by
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (d : ℝ) * (4 * w + 2) by positivity)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hmul := mul_le_mul_of_nonneg_left hceil.le (show 0 ≤ 2 * (m : ℝ) ^ 2 by positivity)
  have hh : 0 ≤ (m : ℝ) ^ 2 * (8 * w + 3 * d + 3) := by positivity
  nlinarith only [hmul, hmR, hdR, hw, hh,
    mul_nonneg (sq_nonneg (m : ℝ)) (show 0 ≤ 8 * w + 3 * d by positivity)]

private lemma optimized_fixed {e : ℝ} (he : 0 < e) (he' : e < 7 / 24) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      (N : ℝ) * Real.exp (-(2 * Real.sqrt (-Real.log (7 / 24 - e))) * Real.sqrt (Real.log N)) /
        (K * (Real.sqrt (Real.log N) + 1)) ≤ rothNumberNat N := by
  let q : ℝ := 7 / 24 - e
  let a : ℝ := -Real.log q
  let b : ℝ := Real.sqrt a
  let w : ℝ := 24 / e ^ 2
  let H : ℝ := 8 * w + 7
  let K : ℝ := 4 * H * Real.exp a * (1 / b + 2)
  have hq : 0 < q := by dsimp [q]; linarith
  have hq₁ : q < 1 := by dsimp [q]; linarith
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hq hq₁)
  have hb : 0 < b := Real.sqrt_pos.mpr ha
  have hw₀ : 0 ≤ w := by dsimp [w]; positivity
  have hw : 24 ≤ w := by
    dsimp [w]
    rw [le_div_iff₀ (sq_pos_of_pos he)]
    have he₁ : e ≤ 1 := by linarith
    nlinarith only [he, he₁]
  have hwe : 24 ≤ w * e ^ 2 := by
    dsimp [w]
    rw [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos he))]
  have hH : 0 < H := by dsimp [H]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro N hN
  obtain ⟨d, hd, hcost, hdim⟩ := rounded_dimension ha hN
  obtain ⟨m, hm, hNm, hm_sq⟩ := rounded_radix hN hd
  let B := ⌈(d : ℝ) * (4 * w + 2)⌉₊
  have hf := finite_bound hm hNm he he'.le hw hwe (Nat.le_ceil ((d : ℝ) * (4 * w + 2)))
  let s := Real.sqrt (Real.log N)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have hden : 2 * (m : ℝ) ^ 2 * B + 1 ≤
      4 * Real.exp (Real.log N / d) * H * (1 / b + 2) * (s + 1) := by
    calc
      _ ≤ (m : ℝ) ^ 2 * H * (d + 1) := slice_denominator hm hw₀
      _ ≤ (4 * Real.exp (Real.log N / d)) * H * (d + 1) := by gcongr
      _ ≤ (4 * Real.exp (Real.log N / d)) * H * ((1 / b + 2) * (s + 1)) := by gcongr
      _ = _ := by ring
  have hden₀ : 0 < 2 * (m : ℝ) ^ 2 * B + 1 := by positivity
  have hden₁ : 0 < 4 * Real.exp (Real.log N / d) * H * (1 / b + 2) * (s + 1) := by positivity
  have hh := (div_le_div_of_nonneg_left (show 0 ≤ (N : ℝ) * q ^ d by positivity) hden₀ hden).trans hf
  have hqpow : q ^ d = Real.exp (-a * d) := by
    rw [mul_comm (-a), Real.exp_nat_mul]
    have hqa : Real.exp (-a) = q := by dsimp [a]; rw [neg_neg, Real.exp_log hq]
    rw [hqa]
  have hexp : Real.exp (-(2 * b * s + a)) ≤ Real.exp (-a * d - Real.log N / d) := by
    apply Real.exp_le_exp.mpr
    change a * d + Real.log N / d ≤ 2 * b * s + a at hcost
    linarith
  have hrew : (N : ℝ) * q ^ d /
      (4 * Real.exp (Real.log N / d) * H * (1 / b + 2) * (s + 1)) =
      (N : ℝ) * Real.exp (-a * d - Real.log N / d) / (4 * H * (1 / b + 2) * (s + 1)) := by
    rw [hqpow, Real.exp_sub]
    field_simp
  rw [hrew] at hh
  have hh₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg N))
    (show 0 ≤ 4 * H * (1 / b + 2) * (s + 1) by positivity)
  apply le_trans _ (hh₂.trans hh)
  apply le_of_eq
  change (N : ℝ) * Real.exp (-(2 * b) * s) / (K * (s + 1)) = _
  dsimp [K]
  rw [neg_add, Real.exp_add, Real.exp_neg]
  field_simp
  congr 1
  ring

private lemma log_ratio : -Real.log (7 / 24 : ℝ) = Real.log (24 / 7 : ℝ) := by
  rw [← Real.log_inv]
  norm_num

private lemma nearby_exponent {η : ℝ} (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ e < 7 / 24 ∧
      2 * Real.sqrt (-Real.log (7 / 24 - e)) < 2 * Real.sqrt (Real.log (24 / 7)) + η := by
  have hinner : ContinuousAt (fun e : ℝ => 7 / 24 - e) 0 := by fun_prop
  have hcont := ((hinner.log (by norm_num)).neg.sqrt).const_mul 2
  have hlim : Tendsto (fun e : ℝ => 2 * Real.sqrt (-Real.log (7 / 24 - e)))
      (𝓝 0) (𝓝 (2 * Real.sqrt (Real.log (24 / 7)))) := by
    simpa only [Pi.neg_apply, sub_zero, log_ratio] using hcont.tendsto
  have hev := hlim.eventually (eventually_lt_nhds (show
      2 * Real.sqrt (Real.log (24 / 7 : ℝ)) < 2 * Real.sqrt (Real.log (24 / 7)) + η by linarith))
  obtain ⟨l, u, h₀, hI⟩ := hev.exists_Ioo_subset
  obtain ⟨e, he, he'⟩ := exists_between (show (0 : ℝ) < min u (7 / 24) from
    lt_min h₀.2 (by norm_num))
  exact ⟨e, he, he'.trans_le (min_le_right _ _), hI ⟨h₀.1.trans he, he'.trans_le (min_le_left _ _)⟩⟩

private lemma exp_dominates_linear {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∀ᶠ s : ℝ in atTop, K * (s + 1) ≤ Real.exp (c * s) := by
  have hh := (isLittleO_pow_exp_pos_mul_atTop 1 hc).bound
    (show 0 < 1 / (2 * K) by positivity)
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with s hs hs₁
  simp only [pow_one, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ s by linarith),
    abs_of_pos (Real.exp_pos _)] at hs
  have hmul : 2 * K * s ≤ Real.exp (c * s) := by
    calc
      _ ≤ (2 * K) * ((1 / (2 * K)) * Real.exp (c * s)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by field_simp
  nlinarith only [hmul, mul_le_mul_of_nonneg_left hs₁ hK.le]

private lemma exponential_bound {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-(2 * Real.sqrt (Real.log (24 / 7)) + η) * Real.sqrt (Real.log N)) ≤
        rothNumberNat N := by
  obtain ⟨e, he, he', hexp⟩ := nearby_exponent hη
  obtain ⟨K, hK, hbound⟩ := optimized_fixed he he'
  let A := 2 * Real.sqrt (-Real.log (7 / 24 - e))
  let D := 2 * Real.sqrt (Real.log (24 / 7)) + η
  have hc : 0 < D - A := sub_pos.mpr hexp
  have hlim : Tendsto (fun N : ℕ => Real.sqrt (Real.log N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hh := hlim.eventually (exp_dominates_linear hK hc)
  filter_upwards [hh, eventually_ge_atTop 2] with N hN hN₂
  let s := Real.sqrt (Real.log N)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hden : 0 < K * (s + 1) := by positivity
  have hcmp : (N : ℝ) * Real.exp (-D * s) ≤
      (N : ℝ) * Real.exp (-A * s) / (K * (s + 1)) := by
    rw [le_div_iff₀ hden]
    calc
      _ ≤ (N : ℝ) * Real.exp (-D * s) * Real.exp ((D - A) * s) := by
        exact mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  exact hcmp.trans (hbound N hN₂)

private lemma base_change_algebra {L b A s ε : ℝ} (hb : 0 < b) (hb_sq : b ^ 2 = L) :
    L * (-(2 * (A / b) + ε) * (s / b)) = -(2 * A + ε * b) * s := by
  rw [← hb_sq]
  field_simp [hb.ne']

private lemma base_change (N : ℕ) (hN : 1 ≤ N) (ε : ℝ) :
    (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (24 / 7)) + ε) * Real.sqrt (Real.logb 2 N)) =
      Real.exp (-(2 * Real.sqrt (Real.log (24 / 7)) + ε * Real.sqrt (Real.log 2)) *
        Real.sqrt (Real.log N)) := by
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hA : 0 ≤ Real.log (24 / 7 : ℝ) := Real.log_nonneg (by norm_num)
  have hNN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  rw [Real.rpow_def_of_pos (by norm_num)]
  unfold Real.logb
  rw [Real.sqrt_div hA, Real.sqrt_div hNN]
  congr 1
  exact base_change_algebra (Real.sqrt_pos.mpr hL) (Real.sq_sqrt hL.le)

/-- The leading constant in Theorem 1.1 is strictly smaller than Behrend's constant. -/
public theorem leading_constant_lt_behrend :
    2 * Real.sqrt (Real.logb 2 (24 / 7)) < 2 * Real.sqrt 2 := by
  have h₀ : 0 ≤ Real.logb 2 (24 / 7 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
  have h₁ : Real.logb 2 (24 / 7 : ℝ) < Real.logb 2 ((2 : ℝ) ^ 2) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h₂ : Real.logb 2 ((2 : ℝ) ^ 2) = 2 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [h₂] at h₁
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt h₀ h₁) (by norm_num)

/-- The Elsholtz–Hunter–Proske–Sauermann lower bound for the largest size of a
three-term-progression-free subset of `{0, ..., N - 1}`. For every `ε > 0`, the bound holds
for all sufficiently large positive `N`, namely
`N * 2 ^ (-(2 * √(log₂ (24 / 7)) + ε) * √(log₂ N)) ≤ rothNumberNat N`. -/
public theorem roth_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-(2 * Real.sqrt (Real.logb 2 (24 / 7)) + ε) *
        Real.sqrt (Real.logb 2 N)) ≤ (rothNumberNat N : ℝ) := by
  intro ε hε
  have hη : 0 < ε * Real.sqrt (Real.log (2 : ℝ)) :=
    mul_pos hε (Real.sqrt_pos.mpr (Real.log_pos (by norm_num)))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (exponential_bound hη)
  refine ⟨max M 1, le_max_right _ _, ?_⟩
  intro N hN
  have hN₁ : 1 ≤ N := (le_max_right M 1).trans hN
  rw [base_change N hN₁ ε]
  exact hM N ((le_max_left M 1).trans hN)

end ImprovedBehrend
