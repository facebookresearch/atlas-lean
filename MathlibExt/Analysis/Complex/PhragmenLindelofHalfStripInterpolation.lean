/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PhragmenLindelofHalfStrip

@[expose] public section

open Complex Set Filter Asymptotics

/-!
# Phragmén–Lindelöf principle in a vertical half-strip with exponential boundary growth

On the vertical half-strip `Ioo a b ×ℂ Ioi T = {w : ℂ | a < re w < b, T < im w}`, a function
holomorphic on the half-strip and continuous on its closure, of double-exponential growth of rate
less than `π / (b - a)` as `im w → ∞`, that grows at most like `exp (α * im w)` on the side
`re w = a`, at most like `exp (β * im w)` on the side `re w = b`, and is bounded on the bottom edge
grows at most like `exp ((α + (β - α) * (re w - a) / (b - a)) * im w)` inside, the exponent
interpolating linearly between the two sides. The mirror statement in the half-strip
`Ioo a b ×ℂ Iio T` follows through `w ↦ -w`.
-/

namespace PhragmenLindelof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- The interpolated exponent stays between `-(|α| + |β|)` and `|α| + |β|` on `[a, b]`.
private theorem abs_interp_le {a b α β x : ℝ} (hab : a < b) (hxa : a ≤ x) (hxb : x ≤ b) :
    |α + (β - α) * (x - a) / (b - a)| ≤ |α| + |β| := by
  obtain ⟨t, ht⟩ : ∃ t, t = (x - a) / (b - a) := ⟨_, rfl⟩
  have ht₀ : 0 ≤ t := ht ▸ div_nonneg (by linarith) (by linarith)
  have ht₁ : t ≤ 1 := ht ▸ (div_le_one (by linarith)).2 (by linarith)
  have hrw : α + (β - α) * (x - a) / (b - a) = α + (β - α) * t := by
    rw [ht]
    ring
  have h₁ : 0 ≤ (1 - t) * (|α| + α) := mul_nonneg (by linarith) (by linarith [neg_abs_le α])
  have h₂ : 0 ≤ t * (|β| + β) := mul_nonneg ht₀ (by linarith [neg_abs_le β])
  have h₃ : 0 ≤ (1 - t) * (|α| - α) := mul_nonneg (by linarith) (by linarith [le_abs_self α])
  have h₄ : 0 ≤ t * (|β| - β) := mul_nonneg ht₀ (by linarith [le_abs_self β])
  have h₅ : 0 ≤ t * |α| := mul_nonneg ht₀ (abs_nonneg α)
  have h₆ : 0 ≤ (1 - t) * |β| := mul_nonneg (by linarith) (abs_nonneg β)
  rw [hrw]
  exact abs_le.2 ⟨by linarith, by linarith⟩

-- For `y ≥ 0`, a linear term and a double exponential of rate `c` are absorbed by a double
-- exponential of any positive rate `c' ≥ c`.
private theorem add_le_mul_exp_of_le {c c' K B y : ℝ} (hcc' : c ≤ c') (hc' : 0 < c')
    (hK : 0 ≤ K) (hy : 0 ≤ y) :
    K * y + B * Real.exp (c * y) ≤ (K / c' + |B|) * Real.exp (c' * y) := by
  have h₁ : K * y ≤ K / c' * Real.exp (c' * y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc', mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c' * y)]) hK
  have h₂ : B * Real.exp (c * y) ≤ |B| * Real.exp (c' * y) :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hcc' hy))
        (abs_nonneg B))
  linarith

/-- **Phragmén–Lindelöf principle with exponential boundary growth** in the vertical half-strip
`U = Ioo a b ×ℂ Ioi T = {w : ℂ | a < re w < b, T < im w}`. Let `f : ℂ → E` be differentiable on
`U` and continuous on its closure, with
`f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 U] fun w ↦ exp (B * exp (c * |im w|))` for some `B` and
some `c < π / (b - a)`. If, where `T ≤ im w`, `‖f w‖ ≤ C * exp (α * im w)` on the side `re w = a`
and `‖f w‖ ≤ C * exp (β * im w)` on the side `re w = b`, and `‖f w‖ ≤ M` on the bottom edge
`im w = T`, then for some constant `C'`

`‖f w‖ ≤ C' * exp ((α + (β - α) * (re w - a) / (b - a)) * im w)`

on the closed half-strip: the exponent interpolates linearly between the two sides. (The proof
takes `C' = max C (M * exp ((|α| + |β|) * |T|))`; the statement asserts only that some `C'`
exists.)

The proof applies `PhragmenLindelof.upper_vertical_half_strip` to `exp (φ w) • f w` with
`φ w = I * (α * w + (β - α) / (b - a) * (w - a) ^ 2 / 2)`, whose modulus
`exp (-(α + (β - α) * (re w - a) / (b - a)) * im w)` cancels the growth on the sides. -/
theorem exists_norm_le_mul_exp_interp_of_upper_vertical_half_strip
    {a b T C M α β : ℝ} {f : ℂ → E}
    (hd : DiffContOnCl ℂ f (Ioo a b ×ℂ Ioi T))
    (hgr : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo a b ×ℂ Ioi T)]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)))
    (ha : ∀ w : ℂ, w.re = a → T ≤ w.im → ‖f w‖ ≤ C * Real.exp (α * w.im))
    (hb : ∀ w : ℂ, w.re = b → T ≤ w.im → ‖f w‖ ≤ C * Real.exp (β * w.im))
    (hT : ∀ w : ℂ, w.im = T → a ≤ w.re → w.re ≤ b → ‖f w‖ ≤ M) :
    ∃ C', ∀ w : ℂ, a ≤ w.re → w.re ≤ b → T ≤ w.im →
      ‖f w‖ ≤ C' * Real.exp ((α + (β - α) * (w.re - a) / (b - a)) * w.im) := by
  set C' := max C (M * Real.exp ((|α| + |β|) * |T|)) with hC'
  refine ⟨C', ?_⟩
  -- If `b ≤ a`, the closed half-strip lies on the side `re w = a`.
  rcases lt_or_ge a b with hab | hba
  swap
  · intro w hwa hwb hwT
    have hw : w.re = a := le_antisymm (hwb.trans hba) hwa
    simpa [hw] using (ha w hw hwT).trans
      (mul_le_mul_of_nonneg_right (le_max_left C _) (Real.exp_pos _).le)
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = (β - α) / (b - a) / 2 := ⟨_, rfl⟩
  set F : ℂ → E := fun w => exp (I * (α * w + ν * ((w - a) * (w - a)))) • f w with hF
  -- The weight has modulus `exp (-(α + (β - α) * (re w - a) / (b - a)) * im w)`.
  have hFn : ∀ w : ℂ, ‖F w‖ =
      Real.exp (-((α + (β - α) * (w.re - a) / (b - a)) * w.im)) * ‖f w‖ := by
    intro w
    simp only [hF, norm_smul, Complex.norm_exp]
    congr 2
    simp only [mul_re, I_re, I_im, add_re, add_im, mul_im, sub_re, sub_im, ofReal_re, ofReal_im]
    rw [hν]
    field_simp
    ring
  have hFd : DiffContOnCl ℂ F (Ioo a b ×ℂ Ioi T) := by
    have : Differentiable ℂ fun w : ℂ => exp (I * (α * w + ν * ((w - a) * (w - a)))) := by
      fun_prop
    exact this.diffContOnCl.smul hd
  -- The growth hypothesis carries over to `F`, with a slightly larger rate.
  have hgr' : ∃ c < Real.pi / (b - a), ∃ B,
      F =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo a b ×ℂ Ioi T)]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)) := by
    obtain ⟨c, hc, B, hO⟩ := hgr
    obtain ⟨c', ⟨hcc', hc'₀⟩, hc'π⟩ : ∃ c', (c < c' ∧ 0 < c') ∧ c' < Real.pi / (b - a) := by
      simpa only [max_lt_iff] using exists_between (max_lt hc (div_pos Real.pi_pos hba))
    refine ⟨c', hc'π, (|α| + |β|) / c' + |B|, ?_⟩
    have hFO : F =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo a b ×ℂ Ioi T)]
        fun w ↦ Real.exp ((|α| + |β|) * |w.im|) * ‖f w‖ := by
      refine IsBigO.of_bound 1 (eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_))
      rw [hFn, one_mul, norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      calc -((α + (β - α) * (w.re - a) / (b - a)) * w.im)
          ≤ |(α + (β - α) * (w.re - a) / (b - a)) * w.im| := neg_le_abs _
        _ = |α + (β - α) * (w.re - a) / (b - a)| * |w.im| := abs_mul _ _
        _ ≤ (|α| + |β|) * |w.im| :=
          mul_le_mul_of_nonneg_right (abs_interp_le hab hw.1.1.le hw.1.2.le) (abs_nonneg _)
    refine (hFO.trans ((isBigO_refl _ _).mul hO.norm_left)).trans (isBigO_of_le _ fun w => ?_)
    rw [← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact add_le_mul_exp_of_le hcc'.le hc'₀ (by positivity) (abs_nonneg _)
  -- On the sides, the weight cancels the boundary growth.
  have hsa : ∀ w : ℂ, w.re = a → T ≤ w.im → ‖F w‖ ≤ C' := by
    intro w hw hwT
    rw [hFn, hw, sub_self, mul_zero, zero_div, add_zero]
    calc Real.exp (-(α * w.im)) * ‖f w‖ ≤ Real.exp (-(α * w.im)) * (C * Real.exp (α * w.im)) :=
          mul_le_mul_of_nonneg_left (ha w hw hwT) (Real.exp_pos _).le
      _ = C := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ C' := le_max_left _ _
  have hsb : ∀ w : ℂ, w.re = b → T ≤ w.im → ‖F w‖ ≤ C' := by
    intro w hw hwT
    have hβ : α + (β - α) * (w.re - a) / (b - a) = β := by
      rw [hw, mul_div_assoc, div_self hba.ne', mul_one]
      ring
    rw [hFn, hβ]
    calc Real.exp (-(β * w.im)) * ‖f w‖ ≤ Real.exp (-(β * w.im)) * (C * Real.exp (β * w.im)) :=
          mul_le_mul_of_nonneg_left (hb w hw hwT) (Real.exp_pos _).le
      _ = C := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ C' := le_max_left _ _
  -- On the bottom edge, the weight is bounded.
  have hsT : ∀ w : ℂ, w.im = T → a ≤ w.re → w.re ≤ b → ‖F w‖ ≤ C' := by
    intro w hw hwa hwb
    rw [hFn]
    have hℓ := abs_interp_le (α := α) (β := β) hab hwa hwb
    calc Real.exp (-((α + (β - α) * (w.re - a) / (b - a)) * w.im)) * ‖f w‖
        ≤ Real.exp ((|α| + |β|) * |T|) * M := by
          refine mul_le_mul (Real.exp_le_exp.2 ?_) (hT w hw hwa hwb) (norm_nonneg _)
            (Real.exp_pos _).le
          rw [hw]
          calc -((α + (β - α) * (w.re - a) / (b - a)) * T)
              ≤ |(α + (β - α) * (w.re - a) / (b - a)) * T| := neg_le_abs _
            _ = |α + (β - α) * (w.re - a) / (b - a)| * |T| := abs_mul _ _
            _ ≤ (|α| + |β|) * |T| := mul_le_mul_of_nonneg_right hℓ (abs_nonneg _)
      _ = M * Real.exp ((|α| + |β|) * |T|) := mul_comm _ _
      _ ≤ C' := le_max_right _ _
  intro w hwa hwb hwT
  have hFw := upper_vertical_half_strip hFd hgr' hsa hsb hsT w hwa hwb hwT
  have hfF : ‖f w‖ = Real.exp ((α + (β - α) * (w.re - a) / (b - a)) * w.im) * ‖F w‖ := by
    rw [hFn, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hfF, mul_comm]
  exact mul_le_mul_of_nonneg_right hFw (Real.exp_pos _).le

/-- **Phragmén–Lindelöf principle with exponential boundary growth** in the vertical half-strip
`U = Ioo a b ×ℂ Iio T = {w : ℂ | a < re w < b, im w < T}`, the mirror image of
`PhragmenLindelof.exists_norm_le_mul_exp_interp_of_upper_vertical_half_strip`. Let `f : ℂ → E` be
differentiable on `U` and continuous on its closure, with
`f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 U] fun w ↦ exp (B * exp (c * |im w|))` for some `B` and
some `c < π / (b - a)`. If, where `im w ≤ T`, `‖f w‖ ≤ C * exp (α * -im w)` on the side `re w = a`
and `‖f w‖ ≤ C * exp (β * -im w)` on the side `re w = b`, and `‖f w‖ ≤ M` on the top edge
`im w = T`, then for some constant `C'`

`‖f w‖ ≤ C' * exp ((α + (β - α) * (re w - a) / (b - a)) * -im w)`

on the closed half-strip `{w : ℂ | a ≤ re w ≤ b, im w ≤ T}`. The proof applies
`PhragmenLindelof.exists_norm_le_mul_exp_interp_of_upper_vertical_half_strip` to `w ↦ f (-w)`. -/
theorem exists_norm_le_mul_exp_interp_of_lower_vertical_half_strip
    {a b T C M α β : ℝ} {f : ℂ → E}
    (hd : DiffContOnCl ℂ f (Ioo a b ×ℂ Iio T))
    (hgr : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo a b ×ℂ Iio T)]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)))
    (ha : ∀ w : ℂ, w.re = a → w.im ≤ T → ‖f w‖ ≤ C * Real.exp (α * -w.im))
    (hb : ∀ w : ℂ, w.re = b → w.im ≤ T → ‖f w‖ ≤ C * Real.exp (β * -w.im))
    (hT : ∀ w : ℂ, w.im = T → a ≤ w.re → w.re ≤ b → ‖f w‖ ≤ M) :
    ∃ C', ∀ w : ℂ, a ≤ w.re → w.re ≤ b → w.im ≤ T →
      ‖f w‖ ≤ C' * Real.exp ((α + (β - α) * (w.re - a) / (b - a)) * -w.im) := by
  -- If `b ≤ a`, the closed half-strip lies on the side `re w = a`.
  rcases lt_or_ge a b with hab | hba
  swap
  · refine ⟨C, fun w hwa hwb hwT => ?_⟩
    have hw : w.re = a := le_antisymm (hwb.trans hba) hwa
    simpa [hw] using ha w hw hwT
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have H : MapsTo (fun v : ℂ => -v) (Ioo (-b) (-a) ×ℂ Ioi (-T)) (Ioo a b ×ℂ Iio T) := by
    intro v hv
    simp only [mem_reProdIm, mem_Ioo, mem_Ioi, mem_Iio, neg_re, neg_im] at hv ⊢
    exact ⟨⟨by linarith [hv.1.2], by linarith [hv.1.1]⟩, by linarith [hv.2]⟩
  have hd' : DiffContOnCl ℂ (fun v => f (-v)) (Ioo (-b) (-a) ×ℂ Ioi (-T)) :=
    hd.comp differentiable_neg.diffContOnCl H
  have hgr' : ∃ c < Real.pi / (-a - -b), ∃ B,
      (fun v => f (-v)) =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo (-b) (-a) ×ℂ Ioi (-T))]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)) := by
    obtain ⟨c, hc, B, hO⟩ := hgr
    refine ⟨c, by rwa [neg_sub_neg], B, ?_⟩
    have : Tendsto (fun v : ℂ => -v)
        (comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo (-b) (-a) ×ℂ Ioi (-T)))
        (comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo a b ×ℂ Iio T)) := by
      refine (tendsto_comap_iff.2 ?_).inf H.tendsto
      simpa [Function.comp_def] using tendsto_comap
    simpa [Function.comp_def] using hO.comp_tendsto this
  obtain ⟨C', hC'⟩ := exists_norm_le_mul_exp_interp_of_upper_vertical_half_strip
    (f := fun v => f (-v)) (α := β) (β := α) (C := C) (M := M) hd' hgr'
    (fun w h₁ h₂ => by simpa using hb (-w) (by simp [h₁]) (by simp; linarith))
    (fun w h₁ h₂ => by simpa using ha (-w) (by simp [h₁]) (by simp; linarith))
    (fun w h₁ h₂ h₃ => hT (-w) (by simp [h₁]) (by simp; linarith) (by simp; linarith))
  refine ⟨C', fun w hwa hwb hwT => ?_⟩
  have h := hC' (-w) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  have he : β + (α - β) * ((-w).re - -b) / (-a - -b) = α + (β - α) * (w.re - a) / (b - a) := by
    rw [neg_re, show -a - -b = b - a by ring]
    field_simp
    ring
  simpa only [neg_neg, he, neg_im] using h

end PhragmenLindelof
