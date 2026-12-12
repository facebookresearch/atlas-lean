/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingShift
import MathlibExt.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing
import MathlibExt.GameTheory.MechanismDesign.ChopFeasibility
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Tests for Lemma 8 (the shift step) and the choice of its cuts

Curves `t k q = min (2q) (k (1 - q))` for `k > 0`: nondecreasing on `[0, a]`, `a = k/(2 + k)`, with
slope `2` there, and linear to `(1, 0)` after, so the monopoly price is `2`. With a special
equal-revenue buyer of mass `1/2` (the law of `(1/2)(1 - q)`):
* `k = 1` (`a = 1/3`, `t(a) = 2/3`): `1/2 + t(0) < 1 ≤ 1/2 + t(a)`. The instance is feasible
  above `1`. The cuts exist (Lemma 8), and any cut of `exists_cuts` is forced: `z = 1/4` with
  `θ = 2`. Here the selling probability jumps at `θ = 2` from `1/3` to `0` (the flat stretch of
  slope `2`), and the cut lies strictly inside, chosen by the intermediate value theorem.
* `k = 1/4` (`a = 1/9`, `t(a) = 2/9`): `1/2 + t(a) < 1`, the case in which every buyer is cut at
  `a`. The instance is feasible above `1` and Lemma 8 applies.
* The case `r₀ + ∑ rᵢ(0) = 1`, with no ordinary buyer (special mass `1`) and with an ordinary
  buyer `min (1/2) ((3/4)(1 - q))` whose curve is flat on `[0, 1/3]` (special mass `1/2`): both
  instances are feasible above `1`, Lemma 8 applies, and both sides of `exists_cuts` hold.
* Control for the hypothesis `r₀ + ∑ rᵢ(0) ≤ 1`: with the curve `min (3/4 + q) (1 - q)` and
  `r₀ = 1/2`, no cut in `[0, a]` makes `r₀ + r(z) = 1`.
-/

open MeasureTheory Set Filter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingShift

private lemma concave_affine (s u : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => s + u * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq (by
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring)⟩

/-- The curve `min (2q) (k (1 - q))`. -/
private noncomputable def t (k q : ℝ) : ℝ := min (2 * q) (k * (1 - q))

private lemma t_concave (k : ℝ) : ConcaveOn ℝ (Icc 0 1) (t k) := by
  refine ((concave_affine 0 2).inf (concave_affine k (-k))).congr fun q _ => ?_
  change min (0 + 2 * q) (k + -k * q) = min (2 * q) (k * (1 - q))
  congr 1 <;> ring

private lemma t_cont (k : ℝ) : ContinuousOn (t k) (Icc 0 1) := by unfold t; fun_prop

private lemma t_zero (k : ℝ) (hk : 0 < k) : t k 0 = 0 := by
  simp only [t]; rw [min_eq_left (by linarith)]; ring

private lemma t_mono {k : ℝ} (hk : 0 < k) : MonotoneOn (t k) (Icc 0 (k / (2 + k))) := by
  have h2k : 0 < 2 + k := by linarith
  intro x hx y hy hxy
  have hx' : x * (2 + k) ≤ k := by rw [← le_div_iff₀ h2k]; exact hx.2
  have hy' : y * (2 + k) ≤ k := by rw [← le_div_iff₀ h2k]; exact hy.2
  simp only [t]
  rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
  linarith

private lemma t_peak {k : ℝ} (hk : 0 < k) : t k (k / (2 + k)) = 2 * k / (2 + k) := by
  have h2k : 0 < 2 + k := by linarith
  simp only [t]
  rw [min_eq_left (le_of_eq (by field_simp; ring))]
  ring

private lemma t_lin {k : ℝ} (hk : 0 < k) : ∀ q ∈ Icc (k / (2 + k)) 1,
    t k q = t k (k / (2 + k)) * (1 - q) / (1 - k / (2 + k)) := by
  intro q hq
  have h2k : 0 < 2 + k := by linarith
  have hq' : k ≤ q * (2 + k) := by rw [← div_le_iff₀ h2k]; exact hq.1
  rw [t_peak hk]
  simp only [t]
  rw [min_eq_right (by nlinarith)]
  field_simp
  ring

private lemma t_below (k : ℝ) {q : ℝ} : t k q ≤ 2 * q := min_le_left _ _

private lemma t_Iio {k p : ℝ} (hk : 0 < k) (hp : 0 < p) (hp2 : p ≤ 2) :
    (valueLaw (t k)).real (Iio p) = p / (p + k) := by
  have h2k : 0 < 2 + k := by linarith
  have ha1 : k / (2 + k) < 1 := by rw [div_lt_one h2k]; linarith
  rw [real_Iio_valueLaw_of_linearTail (t_concave k) (t_cont k) (t_zero k hk).ge
    (div_pos hk h2k) ha1 (t_lin hk) (by rw [t_peak hk]; positivity) hp
    (by rw [t_peak hk, div_div_div_cancel_right₀ h2k.ne']; field_simp; linarith), t_peak hk]
  congr 2
  field_simp
  ring

private lemma real_Iio_equalRevenue {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    (valueLaw fun q => c * (1 - q)).real (Iio p) = p / (p + c) := by
  have hcc : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => c * (1 - q)) :=
    (concave_affine c (-c)).congr fun q _ => by ring
  have hct : ContinuousOn (fun q : ℝ => c * (1 - q)) (Icc 0 1) := by fun_prop
  rw [valueLaw_real_Iio hcc hct (by simpa using hc), sellQuantile_equalRevenue hc hp]
  have : p + c ≠ 0 := by linarith
  field_simp
  ring

/-- The special buyer of mass `1/2`. -/
private noncomputable abbrev sp : Measure ℝ := valueLaw fun q => (1 / 2 : ℝ) * (1 - q)
/-- The special buyer of mass `1`. -/
private noncomputable abbrev sp1 : Measure ℝ := valueLaw fun q => (1 : ℝ) * (1 - q)

/-- Feasibility of the instance `sp, valueLaw (t k)` above `1`, for `k = 1` and `k = 1/4`. -/
private lemma feasible {k : ℝ} (hk : k = 1 ∨ k = 1 / 4) {p : ℝ} (hp : 1 < p) :
    ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons sp fun _ : Fin 1 => valueLaw (t k) : Fin 2 → Measure ℝ) ≤ 1 := by
  have hk0 : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  rcases le_or_gt p 2 with h2 | h2
  · have hprob : ∀ i : Fin 2, IsProbabilityMeasure
        ((Fin.cons sp fun _ : Fin 1 => valueLaw (t k) : Fin 2 → Measure ℝ) i) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change IsProbabilityMeasure sp; infer_instance
      · change IsProbabilityMeasure (valueLaw (t k)); infer_instance
    rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two]
    simp only [Fin.cons_zero, Fin.cons_one]
    rw [real_Iio_equalRevenue (by norm_num) (by linarith), t_Iio hk0 (by linarith) h2]
    have h1 : 0 < p + 1 / 2 := by linarith
    have h3 : 0 < p + k := by linarith
    rw [show p * (1 - p / (p + 1 / 2) * (p / (p + k))) =
      p * (p * (k + 1 / 2) + k / 2) / ((p + 1 / 2) * (p + k)) by field_simp; ring,
      div_le_one (by positivity)]
    rcases hk with rfl | rfl <;> nlinarith
  · have h := integral_anonymousReceipt_cons_eq_of_le_mul sp (s := fun _ : Fin 1 => t k)
      (fun _ => t_concave k) (fun _ => t_cont k) (fun _ => (t_zero k hk0).ge)
      (c := 1 / 2) (by norm_num) (fun _ q _ => t_below k) h2 (by linarith)
      (real_Iio_equalRevenue (by norm_num) (by linarith))
    rw [h.1]
    linarith [h.2]

/-- **Lemma 8 for `k = 1`.** -/
example : ∃ z : Fin 1 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 3) ∧
    1 / 2 + ∑ _i : Fin 1, t 1 0 +
        ∫ x in Ioi 0, (1 - ∏ _i : Fin 1, (1 - (virtualLaw (t 1)).real (Ici x))) ≤
      1 + ∫ x in Ioi 0, (1 - ∏ i, (1 - (virtualLaw (shift (t 1) (1 / 3) (z i))).real (Ici x))) ∧
    ∀ p, 1 < p → ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons sp1 fun i => valueLaw (shift (t 1) (1 / 3) (z i)) : Fin 2 → Measure ℝ) ≤ 1 := by
  have ha : (1 : ℝ) / (2 + 1) = 1 / 3 := by norm_num
  have h := exists_shift sp sp1 (r := fun _ : Fin 1 => t 1) (a := fun _ => 1 / 3) (r₀ := 1 / 2)
    (fun _ => t_concave 1) (fun _ => t_cont 1) (fun _ => (t_zero 1 one_pos).ge)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => ha ▸ t_mono one_pos)
    (fun _ => ha ▸ t_lin one_pos) (fun _ => by rw [← ha, t_peak one_pos]; norm_num) le_rfl
    (fun p hp => real_Iio_equalRevenue (by norm_num) (by linarith))
    (fun p hp => real_Iio_equalRevenue zero_le_one (by linarith))
    (fun p hp => feasible (Or.inl rfl) hp)
  exact h

/-- **The cut is forced for `k = 1`.** Every outcome of `exists_cuts` for this instance is the
second one, with `z = 1/4` and `θ = 2`. -/
example : ∃ θ : ℝ, θ = 2 ∧ ∃ z : Fin 1 → ℝ, z 0 = 1 / 4 ∧ 1 / 2 + ∑ i, t 1 (z i) = 1 := by
  have ha : (1 : ℝ) / (2 + 1) = 1 / 3 := by norm_num
  have hpk : t 1 (1 / 3) = 2 / 3 := by rw [← ha, t_peak one_pos]; norm_num
  rcases exists_cuts (r := fun _ : Fin 1 => t 1) (a := fun _ => 1 / 3) (r₀ := 1 / 2)
    (fun _ => t_concave 1) (fun _ => t_cont 1) (fun _ => (t_zero 1 one_pos).ge)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => ha ▸ t_mono one_pos)
    (fun _ => ha ▸ t_lin one_pos) (fun _ => by rw [hpk]; norm_num)
    (by rw [Fin.sum_univ_one, t_zero 1 one_pos]; norm_num)
    (by rw [Fin.sum_univ_one, hpk]; norm_num) with
      h0 | ⟨θ, hθ1, z, hz, hsum, hsell, hpeak, -⟩
  · simp [t_zero 1 one_pos] at h0
  · have hz0 : z 0 = 1 / 4 := by
      simp only [Finset.univ_unique, Finset.sum_singleton] at hsum
      have hm : t 1 (z default) = 2 * z default := by
        simp only [t]; rw [min_eq_left (by linarith [(hz default).2])]
      have : (default : Fin 1) = 0 := rfl
      rw [this] at hm hsum
      linarith
    have hθ2 : θ ≤ 2 := by
      have := hsell 0
      rw [hz0] at this
      norm_num [t] at this
      linarith
    have h2θ : 2 ≤ θ := by
      have := hpeak 0 (by rw [hz0]; norm_num)
      rw [hpk] at this
      norm_num at this
      exact this
    exact ⟨θ, le_antisymm hθ2 h2θ, z, hz0, hsum⟩

/-- **Lemma 8 for `k = 1/4`**, where `1/2 + t(a) < 1` and every buyer is cut at `a`. -/
example : ∃ z : Fin 1 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 9) ∧
    ∀ p, 1 < p → ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons sp1 fun i => valueLaw (shift (t (1 / 4)) (1 / 9) (z i)) : Fin 2 → Measure ℝ) ≤
        1 := by
  have hk : (0 : ℝ) < 1 / 4 := by norm_num
  have ha : (1 / 4 : ℝ) / (2 + 1 / 4) = 1 / 9 := by norm_num
  obtain ⟨z, hz, -, hf⟩ := exists_shift sp sp1 (r := fun _ : Fin 1 => t (1 / 4))
    (a := fun _ => 1 / 9) (r₀ := 1 / 2) (fun _ => t_concave _) (fun _ => t_cont _)
    (fun _ => (t_zero _ hk).ge) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => ha ▸ t_mono hk) (fun _ => ha ▸ t_lin hk)
    (fun _ => by rw [← ha, t_peak hk]; norm_num) le_rfl
    (fun p hp => real_Iio_equalRevenue (by norm_num) (by linarith))
    (fun p hp => real_Iio_equalRevenue zero_le_one (by linarith))
    (fun p hp => feasible (Or.inr rfl) hp)
  exact ⟨z, hz, hf⟩

/-- `1/2 + t(a) < 1` for `k = 1/4`. -/
example : (1 / 2 : ℝ) + t (1 / 4) (1 / 9) < 1 := by norm_num [t]

/-- **Control for `r₀ + ∑ rᵢ(0) ≤ 1`.** For `r(q) = min (3/4 + q) (1 - q)` (`a = 1/8`) and
`r₀ = 1/2`, no cut `z ∈ [0, 1/8]` gives `1/2 + r(z) = 1`, since `r(z) ≥ 3/4`. -/
example : ¬ ∃ z ∈ Icc (0 : ℝ) (1 / 8), 1 / 2 + min (3 / 4 + z) (1 - z) = 1 := by
  rintro ⟨z, hz, h⟩
  rw [min_eq_left (by linarith [hz.2])] at h
  linarith [hz.1]

/-! ### The case `r₀ + ∑ rᵢ(0) = 1`

`exists_cuts` returns a disjunction whose two sides are not exclusive: in both instances below
`r₀ + ∑ rᵢ(0) = 1` and the second side also holds (with `z = 0`). -/

/-- No ordinary buyer: the special buyer of mass `1` alone. Its receipt `p / (p + 1)` is below
`1`, and Lemma 8 applies with the empty cut vector. -/
example : ∃ z : Fin 0 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ i.elim0) ∧
    ∀ p, 1 < p → ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons sp1 fun i => valueLaw (shift i.elim0 i.elim0 (z i)) : Fin 1 → Measure ℝ) ≤ 1 := by
  obtain ⟨z, hz, -, hf⟩ := exists_shift sp1 sp1 (r := fun i : Fin 0 => i.elim0)
    (a := fun i => i.elim0) (r₀ := 1) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (by norm_num)
    (fun p hp => real_Iio_equalRevenue zero_le_one (by linarith))
    (fun p hp => real_Iio_equalRevenue zero_le_one (by linarith))
    (fun p hp => by
      have h := integral_anonymousReceipt_cons_eq_of_le_mul sp1 (s := fun i : Fin 0 => i.elim0)
        (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (θ := 0) one_pos
        (fun i => i.elim0) (by linarith) (by linarith)
        (real_Iio_equalRevenue zero_le_one (by linarith))
      rw [h.1]
      exact h.2.le)
  exact ⟨z, hz, hf⟩

/-- Both sides of `exists_cuts` hold with no ordinary buyer and `r₀ = 1`. -/
example : (1 : ℝ) + ∑ i : Fin 0, (i.elim0 : ℝ → ℝ) 0 = 1 ∧
    ∃ θ : ℝ, 1 < θ ∧ ∃ z : Fin 0 → ℝ, (1 : ℝ) + ∑ i, (i.elim0 : ℝ → ℝ) (z i) = 1 :=
  ⟨by simp, 2, by norm_num, Fin.elim0, by simp⟩

/-- An ordinary buyer with a flat first stretch: `f(q) = min (1/2) ((3/4)(1 - q))`, constant `1/2`
on `[0, 1/3]` and linear to `(1, 0)` after, monopoly price `3/2`, `f(0) = 1/2`. -/
private noncomputable def f (q : ℝ) : ℝ := min (1 / 2) (3 / 4 * (1 - q))

private lemma f_concave : ConcaveOn ℝ (Icc 0 1) f := by
  refine ((concave_affine (1 / 2) 0).inf (concave_affine (3 / 4) (-(3 / 4)))).congr fun q _ => ?_
  change min (1 / 2 + 0 * q) (3 / 4 + -(3 / 4) * q) = min (1 / 2) (3 / 4 * (1 - q))
  congr 1 <;> ring

private lemma f_cont : ContinuousOn f (Icc 0 1) := by unfold f; fun_prop

private lemma f_flat {q : ℝ} (hq : q ≤ 1 / 3) : f q = 1 / 2 := by
  simp only [f]; rw [min_eq_left (by linarith)]

private lemma f_mono : MonotoneOn f (Icc 0 (1 / 3)) := by
  intro x hx y hy _
  rw [f_flat hx.2, f_flat hy.2]

private lemma f_lin : ∀ q ∈ Icc (1 / 3 : ℝ) 1, f q = f (1 / 3) * (1 - q) / (1 - 1 / 3) := by
  intro q hq
  rw [f_flat le_rfl]
  simp only [f]
  rw [min_eq_right (by linarith [hq.1])]
  ring

/-- Above its monopoly price the flat-start buyer accepts `p` with probability `1/(2p)`. -/
private lemma f_sellQuantile {p : ℝ} (hp : 3 / 2 < p) : sellQuantile f p = 1 / (2 * p) := by
  have hp0 : 0 < p := by linarith
  have hq3 : 1 / (2 * p) < 1 / 3 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have : sellSet f p = Icc 0 (1 / (2 * p)) := by
    ext q
    simp only [sellSet, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨hq0, -⟩, h⟩
      refine ⟨hq0, ?_⟩
      have h' : p * q ≤ 1 / 2 := h.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)]
      linarith
    · rintro ⟨hq0, hq⟩
      have hpq : p * q ≤ 1 / 2 := by
        rw [le_div_iff₀ (by positivity)] at hq
        linarith
      refine ⟨⟨hq0, by linarith⟩, ?_⟩
      rw [f_flat (by linarith)]
      exact hpq
  rw [sellQuantile, this, csSup_Icc (by positivity)]

private lemma f_Iio_low {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 3 / 2) :
    (valueLaw f).real (Iio p) = p / (p + 3 / 4) := by
  have hf0 : 0 ≤ f 0 := by rw [f_flat (by norm_num)]; norm_num
  rw [real_Iio_valueLaw_of_linearTail (a := 1 / 3) f_concave f_cont hf0 (by norm_num)
    (by norm_num) f_lin (by rw [f_flat le_rfl]; norm_num) hp
    (by rw [f_flat le_rfl]; linarith), f_flat le_rfl]
  norm_num

private lemma f_Iio_high {p : ℝ} (hp : 3 / 2 < p) :
    (valueLaw f).real (Iio p) = 1 - 1 / (2 * p) := by
  rw [valueLaw_real_Iio f_concave f_cont (by rw [f_flat (by norm_num)]; norm_num),
    f_sellQuantile hp]

/-- The instance `sp, valueLaw f` (`1/2 + f(0) = 1`) earns at most `1` at every price `p > 1`. -/
private lemma f_feasible {p : ℝ} (hp : 1 < p) :
    ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons sp fun _ : Fin 1 => valueLaw f : Fin 2 → Measure ℝ) ≤ 1 := by
  have hprob : ∀ i : Fin 2, IsProbabilityMeasure
      ((Fin.cons sp fun _ : Fin 1 => valueLaw f : Fin 2 → Measure ℝ) i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change IsProbabilityMeasure sp; infer_instance
    · change IsProbabilityMeasure (valueLaw f); infer_instance
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two]
  simp only [Fin.cons_zero, Fin.cons_one]
  rw [real_Iio_equalRevenue (by norm_num) (by linarith)]
  have h1 : 0 < p + 1 / 2 := by linarith
  rcases le_or_gt p (3 / 2) with h2 | h2
  · rw [f_Iio_low (by linarith) h2]
    have h3 : 0 < p + 3 / 4 := by linarith
    rw [show p * (1 - p / (p + 1 / 2) * (p / (p + 3 / 4))) =
      p * (5 / 4 * p + 3 / 8) / ((p + 1 / 2) * (p + 3 / 4)) by field_simp; ring,
      div_le_one (by positivity)]
    nlinarith
  · rw [f_Iio_high h2]
    rw [show p * (1 - p / (p + 1 / 2) * (1 - 1 / (2 * p))) = p / (p + 1 / 2) by
      field_simp; ring, div_le_one h1]
    linarith

/-- **Lemma 8 with `r₀ + r(0) = 1` and a genuine ordinary buyer.** -/
example : ∃ z : Fin 1 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 3) ∧
    ∀ p, 1 < p → ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons sp1 fun i => valueLaw (shift f (1 / 3) (z i)) : Fin 2 → Measure ℝ) ≤ 1 := by
  obtain ⟨z, hz, -, hf⟩ := exists_shift sp sp1 (r := fun _ : Fin 1 => f) (a := fun _ => 1 / 3)
    (r₀ := 1 / 2) (fun _ => f_concave) (fun _ => f_cont)
    (fun _ => by rw [f_flat (by norm_num)]; norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => f_mono) (fun _ => f_lin)
    (fun _ => by rw [f_flat le_rfl]; norm_num) le_rfl
    (fun p hp => real_Iio_equalRevenue (by norm_num) (by linarith))
    (fun p hp => real_Iio_equalRevenue zero_le_one (by linarith))
    (fun p hp => f_feasible hp)
  exact ⟨z, hz, hf⟩

/-- Both sides of `exists_cuts` hold here: `1/2 + f(0) = 1`, and `θ = 3/2`, `z = 0` satisfy every
condition of the second side. -/
example : (1 / 2 : ℝ) + ∑ _i : Fin 1, f 0 = 1 ∧
    ∃ θ : ℝ, 1 < θ ∧ ∃ z : Fin 1 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 3) ∧
      1 / 2 + ∑ i, f (z i) = 1 ∧ (∀ i, θ * z i ≤ f (z i)) ∧
      (∀ i, z i < 1 / 3 → f (1 / 3) / (1 / 3) ≤ θ) ∧
      (∀ i, ∀ w ∈ Icc (z i) (1 / 3), f w - f (z i) ≤ θ * (w - z i)) := by
  have hf0 : f 0 = 1 / 2 := f_flat (by norm_num)
  refine ⟨by rw [Fin.sum_univ_one, hf0]; norm_num, 3 / 2, by norm_num, fun _ => 0,
    fun _ => ⟨le_rfl, by norm_num⟩, by rw [Fin.sum_univ_one, hf0]; norm_num,
    fun _ => by rw [hf0]; norm_num, fun _ _ => by rw [f_flat le_rfl]; norm_num,
    fun _ w hw => ?_⟩
  rw [f_flat hw.2, hf0]
  nlinarith [hw.1]

#print axioms exists_shift
#print axioms exists_cuts

end MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingShift
