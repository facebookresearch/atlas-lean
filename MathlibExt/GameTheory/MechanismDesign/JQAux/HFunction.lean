/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! # The auxiliary function `H(s, p)` of the anonymous-pricing bound

For `s ∈ [0, 1/√3]` and `p > 1`, Lemma 26 of Jin, Lu, Qi, Tang and Xiao, "Tight approximation
ratio of anonymous pricing", STOC 2019, arXiv:1811.00763 (Appendix B.1), defines

`H(s, p) = ln (1 - 1/p) + ln (1 + s/p) + (p - (1 + s)) (1/(p - 1) + 1/(p + s) - 2/p)`

and proves `H(s, p) < 0` there (`jqH_neg`). The proof of Lemma 11 (Appendix C.4) derives
`H(r₀(0), β) ≥ 0` for a critical instance with `r₀(0) ≤ 1/√3` and `β > 1`, which this
contradicts.

The proof follows the source. By Lemma 27, `∂H/∂s = h(s, p) / (p (p - 1) (p + s)²)` with
`h(s, p) = (p - 2) s² + (3p² - 5p) s - p`. For `p` up to `M_p ≈ 2.2246` this is `≤ 0` on the
whole interval; beyond `M_p` it changes sign once. So it suffices that `H(0, p) < 0` and
`H(1/√3, p) < 0` for `p > 1`. The second holds because `H(1/√3, ·)` is strictly increasing with
limit `0`. Lemma 27 and these two endpoint facts are kept private here, as steps of this proof.
The monotonicity of `h` behind Lemma 27 is proved directly rather than through the source's
analysis of its roots: for `p ≤ 2`, `h(·, p) < 0` on `[0, 1/√3]`; for `p ≥ 2`, `h(·, p)` is
strictly increasing on `[0, ∞)`.
-/

namespace MathlibExt.GameTheory.MechanismDesign.JQAux

open Real Set Filter Topology

/-- The function
`H(s, p) = ln (1 - 1/p) + ln (1 + s/p) + (p - (1 + s)) (1/(p - 1) + 1/(p + s) - 2/p)`
of Lemma 26 of Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763, used for `s ∈ [0, 1/√3]` and
`p > 1`. Here `H` is defined for all real `s` and `p`, with `ln 0 = 0`, `ln x = ln |x|` for
`x < 0`, and `a / 0 = 0`; for example `H(0, 1/2) = 2`. -/
noncomputable def jqH (s p : ℝ) : ℝ :=
  log (1 - 1 / p) + log (1 + s / p) + (p - (1 + s)) * (1 / (p - 1) + 1 / (p + s) - 2 / p)

/- `h(s, p)` of Lemma 27, the numerator of `∂H/∂s`. -/
private def jqh (s p : ℝ) : ℝ := (p - 2) * s ^ 2 + (3 * p ^ 2 - 5 * p) * s - p

/- `1/√3`, written `√3/3`. -/
private noncomputable def jqS : ℝ := √3 / 3

private theorem jqS_eq_one_div : jqS = 1 / √3 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [jqS, eq_div_iff h3.ne', div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem jqS_sq : jqS ^ 2 = 1 / 3 := by
  rw [jqS, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem jqS_pos : 0 < jqS := by unfold jqS; positivity

private theorem jqS_lt_one : jqS < 1 := by
  have := jqS_sq; nlinarith [jqS_pos]

/-! ### The derivative in `s` -/

private theorem jqH_hasDerivAt_s {s p : ℝ} (hp : 1 < p) (hs : 0 ≤ s) :
    HasDerivAt (fun x => jqH x p) (jqh s p / (p * (p - 1) * (p + s) ^ 2)) s := by
  have hp0 : 0 < p := by linarith
  have hps : 0 < p + s := by linarith
  have h1 : HasDerivAt (fun x : ℝ => log (1 + x / p)) ((1 / p) / (1 + s / p)) s := by
    have hne : (1 + s / p) ≠ 0 := by have := div_nonneg hs hp0.le; linarith
    have := (((hasDerivAt_id s).div_const p).const_add 1).log (by simpa using hne)
    simpa using this
  have h2 : HasDerivAt (fun x : ℝ => 1 / (p + x)) (-1 / (p + s) ^ 2) s := by
    have := (hasDerivAt_const s (1 : ℝ)).div ((hasDerivAt_id' s).const_add p) hps.ne'
    convert this using 1
    ring
  have h3 : HasDerivAt (fun x : ℝ => (p - (1 + x)) * (1 / (p - 1) + 1 / (p + x) - 2 / p))
      ((-1) * (1 / (p - 1) + 1 / (p + s) - 2 / p) + (p - (1 + s)) * (-1 / (p + s) ^ 2)) s := by
    have hl : HasDerivAt (fun x : ℝ => p - (1 + x)) (-1) s := by
      simpa using ((hasDerivAt_id s).const_add 1).const_sub p
    have hr : HasDerivAt (fun x : ℝ => 1 / (p - 1) + 1 / (p + x) - 2 / p)
        (-1 / (p + s) ^ 2) s := by
      simpa using (h2.const_add (1 / (p - 1))).sub_const (2 / p)
    exact hl.mul hr
  have := ((hasDerivAt_const s (log (1 - 1 / p))).add h1).add h3
  unfold jqH
  convert this using 1
  unfold jqh
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ### Lemma 27 -/

/- For `p ≤ 2`, `h(·, p) < 0` on `[0, √(1/3)]`. -/
private theorem jqh_neg_of_le_two {s p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hs : s ∈ Icc 0 jqS) :
    jqh s p < 0 := by
  unfold jqh
  have hS := jqS_lt_one
  have hsq : (p - 2) * s ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  rcases le_or_gt (3 * p - 5) 0 with h | h
  · have : (3 * p ^ 2 - 5 * p) * s ≤ 0 := by
      have : 3 * p ^ 2 - 5 * p = p * (3 * p - 5) := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) h) hs.1
    linarith
  · have h31 : 3 * p - 5 ≤ 1 := by linarith
    have : (3 * p ^ 2 - 5 * p) * s < p := by
      have e : 3 * p ^ 2 - 5 * p = p * (3 * p - 5) := by ring
      rw [e]
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 hS
      have : (3 * p - 5) * s < 1 := by nlinarith [hs.1]
      nlinarith
    linarith

/- For `p ≥ 2`, `h(·, p)` is strictly increasing on `[0, ∞)`. -/
private theorem jqh_strictMonoOn_of_two_le {p : ℝ} (hp2 : 2 ≤ p) :
    StrictMonoOn (fun s => jqh s p) (Ici 0) := by
  intro x hx y hy hxy
  simp only [jqh]
  have hx0 : (0 : ℝ) ≤ x := hx
  have : (p - 2) * x ^ 2 ≤ (p - 2) * y ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have : (3 * p ^ 2 - 5 * p) * x < (3 * p ^ 2 - 5 * p) * y :=
    mul_lt_mul_of_pos_left hxy (by nlinarith)
  linarith

/- `M_p = 5/6 + 1/(3√3) + √((5/6 + 1/(3√3))² + 2/(3√3)) ≈ 2.2246` (Lemma 27). -/
private noncomputable def jqMp : ℝ :=
  5 / 6 + 1 / (3 * √3) + √((5 / 6 + 1 / (3 * √3)) ^ 2 + 2 / (3 * √3))

/- `3 √3 · h(√(1/3), p) / √3 = 3√3 p² - (5√3 + 2) p - 2`, so `h(√(1/3), p) ≤ 0` exactly for
`p ≤ M_p` when `p > 0`. -/
private theorem jqh_sqrt_third_le_zero_iff {p : ℝ} (hp : 0 < p) : jqh jqS p ≤ 0 ↔ p ≤ jqMp := by
  have hc : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < √3 := by positivity
  set A := 5 / 6 + 1 / (3 * √3) with hA
  set B := 2 / (3 * √3) with hB
  have hB0 : 0 < B := by positivity
  have hA0 : 0 < A := by positivity
  -- `h(S, p) = √3 (p² - 2 A p - B)`
  have key : jqh jqS p = √3 * (p ^ 2 - 2 * A * p - B) := by
    simp only [jqh, jqS, hA, hB]
    field_simp
    linear_combination (6 * (p - 2)) * hc
  have hiff : √3 * (p ^ 2 - 2 * A * p - B) ≤ 0 ↔ p ^ 2 - 2 * A * p - B ≤ 0 :=
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  rw [key, hiff]
  have hroot : 0 ≤ A ^ 2 + B := by positivity
  have hsq := Real.sq_sqrt hroot
  have hsq0 := Real.sqrt_nonneg (A ^ 2 + B)
  have hAle : A ≤ √(A ^ 2 + B) := (Real.le_sqrt hA0.le hroot).2 (by linarith)
  have hM : jqMp = A + √(A ^ 2 + B) := rfl
  rw [hM]
  constructor
  · intro h
    by_contra hc'
    push Not at hc'
    have : (p - A) ^ 2 > A ^ 2 + B := by nlinarith
    nlinarith
  · intro h
    nlinarith

private theorem two_lt_jqMp : 2 < jqMp := by
  have hc : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < √3 := by positivity
  have hc2 : √3 < 2 := by nlinarith
  set A := 5 / 6 + 1 / (3 * √3)
  set B := 2 / (3 * √3)
  have hB0 : 0 < B := by positivity
  have hA0 : 0 < A := by positivity
  have hlt : A < √(A ^ 2 + B) := (Real.lt_sqrt hA0.le).2 (by linarith)
  have h2A : 2 ≤ 2 * A := by
    have : 1 / 6 ≤ 1 / (3 * √3) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    simp only [A]; linarith
  change 2 < A + √(A ^ 2 + B)
  linarith

/- **Lemma 27, part 1.** For `p ∈ (1, M_p]`, `∂H/∂s ≤ 0` on `[0, √(1/3)]`. -/
private theorem lemma27_part1 {p : ℝ} (hp : 1 < p) (hpM : p ≤ jqMp) {s : ℝ} (hs : s ∈ Icc 0 jqS) :
    jqh s p ≤ 0 := by
  rcases le_or_gt p 2 with hp2 | hp2
  · exact (jqh_neg_of_le_two hp hp2 hs).le
  · have h := (jqh_sqrt_third_le_zero_iff (by linarith)).2 hpM
    exact ((jqh_strictMonoOn_of_two_le hp2.le).monotoneOn hs.1 (mem_Ici.2 jqS_pos.le) hs.2).trans h

/- **Lemma 27, part 2.** For `p > M_p` there is a unique `M_s ∈ (0, √(1/3))` with `∂H/∂s ≤ 0` on
`[0, M_s]` and `∂H/∂s > 0` on `(M_s, √(1/3)]`. -/
private theorem lemma27_part2 {p : ℝ} (hpM : jqMp < p) :
    ∃! Ms, Ms ∈ Ioo 0 jqS ∧ (∀ s ∈ Icc 0 Ms, jqh s p ≤ 0) ∧ (∀ s ∈ Ioc Ms jqS, 0 < jqh s p) := by
  have hp2 : 2 < p := lt_trans two_lt_jqMp hpM
  have hmono := jqh_strictMonoOn_of_two_le hp2.le
  have hS0 := jqS_pos
  have h0 : jqh 0 p < 0 := by simp [jqh]; linarith
  have hS : 0 < jqh jqS p := by
    by_contra h
    push Not at h
    exact absurd ((jqh_sqrt_third_le_zero_iff (by linarith)).1 h) (not_le.2 hpM)
  have hcont : ContinuousOn (fun s => jqh s p) (Icc 0 jqS) := by
    unfold jqh; fun_prop
  obtain ⟨Ms, hMs, hMs0⟩ := intermediate_value_Icc hS0.le hcont ⟨h0.le, hS.le⟩
  have hMs0' : Ms ≠ 0 := by rintro rfl; linarith
  have hMsS : Ms ≠ jqS := by rintro rfl; linarith
  have hmem : Ms ∈ Ioo 0 jqS := ⟨lt_of_le_of_ne hMs.1 (Ne.symm hMs0'), lt_of_le_of_ne hMs.2 hMsS⟩
  refine ⟨Ms, ⟨hmem, fun s hs => ?_, fun s hs => ?_⟩, ?_⟩
  · rw [← hMs0]
    exact hmono.monotoneOn hs.1 (mem_Ici.2 hMs.1) hs.2
  · rw [← hMs0]
    exact hmono (mem_Ici.2 hMs.1) (mem_Ici.2 (hMs.1.trans hs.1.le)) hs.1
  · rintro M ⟨hM, hle, hgt⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · -- `M < Ms`: then `h(Ms) > 0`, but `h(Ms) = 0`
      have := hgt Ms ⟨h, hMs.2⟩
      simp only at hMs0
      linarith
    · have h1 := hle M ⟨hM.1.le, le_rfl⟩
      have h2 := hmono (mem_Ici.2 hMs.1) (mem_Ici.2 hM.1.le) h
      simp only at h2 hMs0
      linarith

/-! ### `H₁` and `H₂` -/

/- **`H₁ < 0`**: `H(0, p) = ln (1 - 1/p) + 1/p < 0` for `p > 1`. -/
private theorem jqH_zero_lt {p : ℝ} (hp : 1 < p) : jqH 0 p < 0 := by
  have hp0 : 0 < p := by linarith
  have hlt : log (1 - 1 / p) < (1 - 1 / p) - 1 := by
    refine Real.log_lt_sub_one_of_pos ?_ ?_
    · rw [sub_pos, div_lt_one hp0]; exact hp
    · intro h; have : 1 / p = 0 := by linarith
      exact absurd this (by positivity)
  have hp1 : p - 1 ≠ 0 := by linarith
  have e : (p - (1 + 0)) * (1 / (p - 1) + 1 / (p + 0) - 2 / p) = 1 / p := by
    field_simp; ring
  have hH : jqH 0 p = log (1 - 1 / p) + 1 / p := by
    unfold jqH; rw [e]; simp
  rw [hH]; linarith

/- The `p`-derivative of `H(s, ·)`. -/
private theorem jqH_hasDerivAt_p {s p : ℝ} (hp : 1 < p) (hs : 0 ≤ s) :
    HasDerivAt (fun x => jqH s x)
      ((-3 * p ^ 3 * s ^ 2 + p ^ 3 - p ^ 2 * s ^ 3 + 9 * p ^ 2 * s ^ 2 + 5 * p ^ 2 * s - p ^ 2 +
        4 * p * s ^ 3 - 2 * p * s ^ 2 - 4 * p * s - 2 * s ^ 3 - 2 * s ^ 2) /
          (p ^ 2 * (p - 1) ^ 2 * (p + s) ^ 2)) p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hps : 0 < p + s := by linarith
  have ha : HasDerivAt (fun x : ℝ => 1 - 1 / x) (1 / p ^ 2) p := by
    have := ((hasDerivAt_id' p).inv hp0.ne').const_sub 1
    convert this using 1
    · funext x; simp [one_div]
    · rw [neg_div, neg_neg]
  have hb : HasDerivAt (fun x : ℝ => 1 + s / x) (-s / p ^ 2) p := by
    have := (((hasDerivAt_id' p).inv hp0.ne').const_mul s).const_add 1
    convert this using 1
    · funext x; simp [div_eq_mul_inv]
    · ring
  have h1 := ha.log (by
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith)
  have h2 := hb.log (by have := div_nonneg hs hp0.le; linarith)
  have hl : HasDerivAt (fun x : ℝ => x - (1 + s)) 1 p := (hasDerivAt_id' p).sub_const _
  have hi1 : HasDerivAt (fun x : ℝ => 1 / (x - 1)) (-1 / (p - 1) ^ 2) p := by
    have := (hasDerivAt_const p (1 : ℝ)).div ((hasDerivAt_id' p).sub_const 1) hp1.ne'
    convert this using 1; ring
  have hi2 : HasDerivAt (fun x : ℝ => 1 / (x + s)) (-1 / (p + s) ^ 2) p := by
    have := (hasDerivAt_const p (1 : ℝ)).div ((hasDerivAt_id' p).add_const s) hps.ne'
    convert this using 1; ring
  have hi3 : HasDerivAt (fun x : ℝ => 2 / x) (-2 / p ^ 2) p := by
    have := (hasDerivAt_const p (2 : ℝ)).div (hasDerivAt_id' p) hp0.ne'
    convert this using 1; ring
  have h3 := hl.mul ((hi1.add hi2).sub hi3)
  have := (h1.add h2).add h3
  unfold jqH
  convert this using 1
  simp only [Pi.add_apply, Pi.sub_apply]
  have hp1' : p - 1 ≠ 0 := hp1.ne'
  have hps' : p + s ≠ 0 := hps.ne'
  have h1p : 1 - 1 / p ≠ 0 := by
    have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  have h2p : 1 + s / p ≠ 0 := by have := div_nonneg hs hp0.le; linarith
  have e1 : 1 - 1 / p = (p - 1) / p := by field_simp
  have e2 : 1 + s / p = (p + s) / p := by field_simp
  rw [e1, e2]
  field_simp
  ring

/- **`H₂ < 0`**: `H(√(1/3), p) < 0` for `p > 1` (strictly increasing, limit `0`). -/
private theorem jqH_sqrt_third_lt {p : ℝ} (hp : 1 < p) : jqH jqS p < 0 := by
  have hS2 := jqS_sq
  have hS0 := jqS_pos
  have hS1 := jqS_lt_one
  -- the derivative is positive
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), 0 < deriv (fun y => jqH jqS y) x := by
    intro x hx
    have hx1 : 1 < x := hx
    rw [(jqH_hasDerivAt_p hx1 hS0.le).deriv]
    refine div_pos ?_ (by have : 0 < x - 1 := by linarith
                          have : 0 < x + jqS := by linarith
                          positivity)
    have hS3 : jqS ^ 3 = jqS / 3 := by rw [pow_succ, hS2]; ring
    rw [hS3, hS2]
    nlinarith [mul_pos (show 0 < x - 1 by linarith) hS0, mul_pos (show 0 < x - 1 by linarith)
      (show 0 < x + 1 by linarith), mul_pos (mul_pos (show 0 < x - 1 by linarith)
      (show 0 < x + 1 by linarith)) hS0]
  have hmono : StrictMonoOn (fun y => jqH jqS y) (Ioi 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 1) ?_ ?_
    · exact fun x hx => (jqH_hasDerivAt_p hx hS0.le).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact hderiv
  -- the limit is `0`
  have hlim : Tendsto (fun y => jqH jqS y) atTop (𝓝 0) := by
    have hinv : Tendsto (fun y : ℝ => 1 / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hSinv : Tendsto (fun y : ℝ => jqS / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have t1 : Tendsto (fun y : ℝ => log (1 - 1 / y)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      rw [sub_zero] at h
      have := (continuousAt_log one_ne_zero).tendsto.comp h
      rw [log_one] at this; exact this
    have t2 : Tendsto (fun y : ℝ => log (1 + jqS / y)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hSinv
      rw [add_zero] at h
      have := (continuousAt_log one_ne_zero).tendsto.comp h
      rw [log_one] at this; exact this
    -- the rational term: `(y - 1 - S) (y (1 - S) + 2 S) / (y (y - 1) (y + S))`
    have t3 : Tendsto (fun y : ℝ => (y - (1 + jqS)) * (1 / (y - 1) + 1 / (y + jqS) - 2 / y))
        atTop (𝓝 0) := by
      have ha : Tendsto (fun y : ℝ => 1 - jqS / (y - 1)) atTop (𝓝 1) := by
        have : Tendsto (fun y : ℝ => y - 1) atTop atTop := tendsto_atTop_add_const_right _ _
          tendsto_id
        have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := jqS)).div_atTop this)
        rw [sub_zero] at h; exact h
      have hb : Tendsto (fun y : ℝ => (1 - jqS) / (y + jqS) + 2 * jqS / (y * (y + jqS)))
          atTop (𝓝 0) := by
        have hy1 : Tendsto (fun y : ℝ => y + jqS) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_id
        have hy2 : Tendsto (fun y : ℝ => y * (y + jqS)) atTop atTop :=
          tendsto_id.atTop_mul_atTop₀ hy1
        have h := ((tendsto_const_nhds (x := 1 - jqS)).div_atTop hy1).add
          ((tendsto_const_nhds (x := 2 * jqS)).div_atTop hy2)
        rw [add_zero] at h; exact h
      have hab := ha.mul hb
      rw [mul_zero] at hab
      refine hab.congr' ?_
      filter_upwards [eventually_gt_atTop 2] with y hy
      have hy0 : y ≠ 0 := by linarith
      have hy1 : y - 1 ≠ 0 := by linarith
      have hyS : y + jqS ≠ 0 := by linarith
      field_simp
      ring
    have := (t1.add t2).add t3
    rw [add_zero, add_zero] at this
    exact this
  -- conclude
  have hle : jqH jqS (p + 1) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (p + 1)] with y hy
    exact hmono.monotoneOn (show (1 : ℝ) < p + 1 by linarith) (lt_of_lt_of_le (by linarith) hy) hy
  linarith [hmono (show (1 : ℝ) < p from hp) (show (1 : ℝ) < p + 1 by linarith)
    (show p < p + 1 by linarith)]

/-! ### Lemma 26 -/

/- `H(·, p)` is antitone where `h ≤ 0` and monotone where `h ≥ 0`. -/
private theorem jqH_antitoneOn {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a)
    (hh : ∀ s ∈ Icc a b, jqh s p ≤ 0) : AntitoneOn (fun x => jqH x p) (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (jqH_hasDerivAt_s hp (ha.trans hx.1)).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Icc]
    exact fun x hx =>
      (jqH_hasDerivAt_s hp (ha.trans hx.1.le)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(jqH_hasDerivAt_s hp (ha.trans hx.1.le)).deriv]
    have hx0 : 0 ≤ x := ha.trans hx.1.le
    exact div_nonpos_of_nonpos_of_nonneg (hh x (Ioo_subset_Icc_self hx))
      (by have : 0 < p - 1 := by linarith
          positivity)

private theorem jqH_monotoneOn {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a)
    (hh : ∀ s ∈ Ioo a b, 0 ≤ jqh s p) : MonotoneOn (fun x => jqH x p) (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (jqH_hasDerivAt_s hp (ha.trans hx.1)).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Icc]
    exact fun x hx =>
      (jqH_hasDerivAt_s hp (ha.trans hx.1.le)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(jqH_hasDerivAt_s hp (ha.trans hx.1.le)).deriv]
    have hx0 : 0 ≤ x := ha.trans hx.1.le
    exact div_nonneg (hh x hx)
      (by have : 0 < p - 1 := by linarith
          positivity)

/- Lemma 26 with the bound written `jqS`. -/
private theorem jqH_neg_of_mem_jqS {s p : ℝ} (hs : s ∈ Icc 0 jqS) (hp : 1 < p) : jqH s p < 0 := by
  have h1 := jqH_zero_lt hp
  have h2 := jqH_sqrt_third_lt hp
  rcases le_or_gt p jqMp with hpM | hpM
  · have hanti := jqH_antitoneOn hp le_rfl fun t ht => lemma27_part1 hp hpM ht
    exact lt_of_le_of_lt (hanti ⟨le_rfl, jqS_pos.le⟩ hs hs.1) h1
  · obtain ⟨Ms, ⟨hMs, hle, hgt⟩, _⟩ := lemma27_part2 hpM
    rcases le_or_gt s Ms with hsM | hsM
    · have hanti := jqH_antitoneOn hp le_rfl hle
      exact lt_of_le_of_lt (hanti ⟨le_rfl, hMs.1.le⟩ ⟨hs.1, hsM⟩ hs.1) h1
    · have hmono := jqH_monotoneOn hp hMs.1.le fun t ht => (hgt t ⟨ht.1, ht.2.le⟩).le
      exact lt_of_le_of_lt (hmono ⟨hsM.le, hs.2⟩ ⟨hMs.2.le, le_rfl⟩ hs.2) h2

/-- `H(s, p) < 0` for all `s ∈ [0, 1/√3]` and `p > 1`: Lemma 26 of Jin, Lu, Qi, Tang and Xiao,
arXiv:1811.00763 (Appendix B.1). -/
theorem jqH_neg {s p : ℝ} (hs : s ∈ Icc 0 (1 / √3)) (hp : 1 < p) : jqH s p < 0 :=
  jqH_neg_of_mem_jqS (jqS_eq_one_div ▸ hs) hp

end MathlibExt.GameTheory.MechanismDesign.JQAux
