/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the proof of `PhragmenLindelof.horizontal_strip` in
`Mathlib/Analysis/Complex/PhragmenLindelof.lean`
(https://github.com/leanprover-community/mathlib4):
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Yury Kudryashov
-/

module

public import Mathlib.Analysis.Complex.PhragmenLindelof

@[expose] public section

open Complex Set Filter Topology

/-!
# Phragmén–Lindelöf principle in a vertical half-strip

Mathlib's `Mathlib/Analysis/Complex/PhragmenLindelof.lean` proves the Phragmén–Lindelöf principle
in full strips, in quadrants and in the right half-plane. This file proves it in the vertical
half-strip `Ioo a b ×ℂ Ioi T = {w : ℂ | a < re w < b, T < im w}`: a bound on the two vertical sides
and on the bottom edge propagates to the whole half-strip, under a double-exponential growth
hypothesis of rate less than `π / (b - a)` as `im w → ∞`, stated in the `IsBigO` form of Mathlib's
strip lemmas. The mirror statement in the half-strip `Ioo a b ×ℂ Iio T` follows through `w ↦ -w`.
-/

namespace PhragmenLindelof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Phragmén–Lindelöf principle** in the vertical half-strip
`U = Ioo a b ×ℂ Ioi T = {w : ℂ | a < re w < b, T < im w}`. Let `f : ℂ → E` be a function such that

* `f` is differentiable on `U` and continuous on its closure;
* `f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 U] fun w ↦ exp (B * exp (c * |im w|))` for some `B` and
  some `c < π / (b - a)`, that is, `‖f w‖ ≤ A * exp (B * exp (c * |im w|))` on `U` for some `A`
  once `|im w|` is large enough;
* `‖f w‖ ≤ M` on the two vertical sides `re w = a` and `re w = b` (where `T ≤ im w`) and on the
  bottom edge `im w = T` (where `a ≤ re w ≤ b`).

Then `‖f w‖ ≤ M` on the closed half-strip `{w : ℂ | a ≤ re w ≤ b, T ≤ im w}`.

The proof adapts that of `PhragmenLindelof.horizontal_strip` in
`Mathlib/Analysis/Complex/PhragmenLindelof.lean`: the function is multiplied by a weight
`exp (ε * (exp u + exp (-u)))`, `ε < 0`, with `u` affine in `w`, which decays
double-exponentially as `im w → ∞`, and the maximum modulus principle is applied on the rectangles
`(a, b) × (T, R)`, whose bottom edge is one more side carrying the boundary bound. -/
theorem upper_vertical_half_strip {a b T M : ℝ} {f : ℂ → E}
    (hd : DiffContOnCl ℂ f (Ioo a b ×ℂ Ioi T))
    (hgr : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo a b ×ℂ Ioi T)]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)))
    (ha : ∀ w : ℂ, w.re = a → T ≤ w.im → ‖f w‖ ≤ M)
    (hb : ∀ w : ℂ, w.re = b → T ≤ w.im → ‖f w‖ ≤ M)
    (hT : ∀ w : ℂ, w.im = T → a ≤ w.re → w.re ≤ b → ‖f w‖ ≤ M) :
    ∀ w : ℂ, a ≤ w.re → w.re ≤ b → T ≤ w.im → ‖f w‖ ≤ M := by
  intro z hza hzb hzT
  -- Points of the boundary are covered by the hypotheses.
  rcases hza.eq_or_lt with hza | hza
  · exact ha z hza.symm hzT
  rcases hzb.eq_or_lt with hzb | hzb
  · exact hb z hzb hzT
  rcases hzT.eq_or_lt with hzT | hzT
  · exact hT z hzT.symm hza.le hzb.le
  have hab : a < b := hza.trans hzb
  -- It suffices to prove `‖f z‖ ≤ M'` for every `M' > M`; in particular `M' > 0`.
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans
    (hT ((a : ℂ) + T * I) (by simp) (by simp) (by simpa using hab.le))
  refine le_of_forall_gt_imp_ge_of_dense fun M' hM' => ?_
  have hM'₀ : 0 < M' := hM₀.trans_lt hM'
  obtain ⟨c, hc, B, hO⟩ := hgr
  obtain ⟨A, hA₀, hA⟩ := hO.exists_pos
  have hba : 0 < b - a := sub_pos.2 hab
  -- Choose `max c 0 < d < π / (b - a)`.
  obtain ⟨d, ⟨hcd, hd₀⟩, hdπ⟩ : ∃ d, (c < d ∧ 0 < d) ∧ d < Real.pi / (b - a) := by
    simpa only [max_lt_iff] using exists_between (max_lt hc (div_pos Real.pi_pos hba))
  have hdh : d * ((b - a) / 2) < Real.pi / 2 := by
    have := (lt_div_iff₀ hba).1 hdπ
    linarith
  set u : ℂ → ℂ := fun w => -(d : ℂ) * I * (w - (((a + b) / 2 : ℝ) : ℂ)) with hu
  set g : ℝ → ℂ → ℂ := fun ε w => exp (ε * (exp (u w) + exp (-u w))) with hg
  /- Since `g ε z → 1` as `ε → 0⁻`, it suffices to prove that `‖g ε z • f z‖ ≤ M'`
    for all negative `ε`. -/
  suffices ∀ᶠ ε : ℝ in 𝓝[<] (0 : ℝ), ‖g ε z • f z‖ ≤ M' by
    refine le_of_tendsto (Tendsto.mono_left ?_ nhdsWithin_le_nhds) this
    apply ((continuous_ofReal.mul continuous_const).cexp.smul continuous_const).norm.tendsto'
    simp
  filter_upwards [self_mem_nhdsWithin] with ε ε₀
  change ε < 0 at ε₀
  -- An upper estimate on `‖g ε w‖` in the closed strip `a ≤ re w ≤ b`.
  obtain ⟨δ, δ₀, hδ⟩ : ∃ δ : ℝ, δ < 0 ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b →
      ‖g ε w‖ ≤ Real.exp (δ * Real.exp (d * |w.im|)) := by
    refine ⟨ε * Real.cos (d * ((b - a) / 2)), mul_neg_of_neg_of_pos ε₀
      (Real.cos_pos_of_mem_Ioo ⟨?_, hdh⟩), fun w hwa hwb => ?_⟩
    · have : 0 < d * ((b - a) / 2) := mul_pos hd₀ (by linarith)
      linarith [Real.pi_pos]
    have hu_re : (u w).re = d * w.im := by
      simp [hu]
    have hu_im : (u w).im = -(d * (w.re - (a + b) / 2)) := by
      simp [hu]
    have him : |(u w).im| ≤ d * ((b - a) / 2) := by
      rw [hu_im, abs_neg, abs_mul, abs_of_pos hd₀]
      gcongr
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc ‖g ε w‖ ≤ Real.exp (ε * Real.cos (d * ((b - a) / 2)) * Real.exp |(u w).re|) :=
          norm_exp_mul_exp_add_exp_neg_le_of_abs_im_le ε₀.le him hdh.le
      _ = Real.exp (ε * Real.cos (d * ((b - a) / 2)) * Real.exp (d * |w.im|)) := by
          rw [hu_re, abs_mul, abs_of_pos hd₀]
  have hg₁ : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → ‖g ε w‖ ≤ 1 := fun w hwa hwb =>
    (hδ w hwa hwb).trans
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg δ₀.le (Real.exp_pos _).le))
  -- Away from the top edge, a bound `‖f w‖ ≤ M` gives `‖g ε w • f w‖ ≤ M'`.
  have hside : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → ‖f w‖ ≤ M → ‖g ε w • f w‖ ≤ M' := by
    intro w hwa hwb hfw
    rw [norm_smul]
    calc ‖g ε w‖ * ‖f w‖ ≤ 1 * M :=
          mul_le_mul (hg₁ w hwa hwb) hfw (norm_nonneg _) zero_le_one
      _ ≤ M' := by linarith
  /- The growth hypothesis implies that `g ε w • f w → 0` as `im w → ∞` in the strip; choose a
    height `R` above which its norm is at most `M'`, as in `horizontal_strip`. -/
  obtain ⟨R, hzR, hR₀, hTR, hR, hAR⟩ : ∃ R : ℝ, z.im < R ∧ 0 < R ∧ T < R ∧
      Real.exp (δ * Real.exp (d * R) + B * Real.exp (c * R) + Real.log A) ≤ M' ∧
      ∀ w : ℂ, |w.im| = R → w ∈ Ioo a b ×ℂ Ioi T →
        ‖f w‖ ≤ A * ‖Real.exp (B * Real.exp (c * |w.im|))‖ := by
    have hlim : Tendsto (fun R => Real.exp (δ * Real.exp (d * R) + B * Real.exp (c * R) +
        Real.log A)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      suffices H : Tendsto (fun R => δ + B * (Real.exp ((d - c) * R))⁻¹) atTop
          (𝓝 (δ + B * 0)) by
        rw [mul_zero, add_zero] at H
        refine Tendsto.atBot_add ?_ tendsto_const_nhds
        simpa only [id, (· ∘ ·), add_mul, mul_assoc, ← div_eq_inv_mul, ← Real.exp_sub,
          ← sub_mul, sub_sub_cancel]
          using H.neg_mul_atTop δ₀ <| Real.tendsto_exp_atTop.comp <|
            tendsto_id.const_mul_atTop hd₀
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
      exact tendsto_inv_atTop_zero.comp <| Real.tendsto_exp_atTop.comp <|
        tendsto_id.const_mul_atTop (sub_pos.2 hcd)
    exact ((eventually_gt_atTop z.im).and ((eventually_gt_atTop 0).and
      ((eventually_gt_atTop T).and ((hlim.eventually (ge_mem_nhds hM'₀)).and
        (eventually_comap.1 (eventually_inf_principal.1 hA.bound)))))).exists
  have htop : ∀ w : ℂ, w.im = R → a < w.re → w.re < b → ‖g ε w • f w‖ ≤ M' := by
    intro w hwR hwa hwb
    have hfw := hAR w (by rw [hwR, abs_of_pos hR₀])
      (mem_reProdIm.2 ⟨⟨hwa, hwb⟩, by rw [mem_Ioi, hwR]; exact hTR⟩)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, hwR, abs_of_pos hR₀] at hfw
    rw [norm_smul]
    calc ‖g ε w‖ * ‖f w‖
        ≤ Real.exp (δ * Real.exp (d * |R|)) * (A * Real.exp (B * Real.exp (c * R))) := by
          refine mul_le_mul ?_ hfw (norm_nonneg _) (Real.exp_pos _).le
          simpa only [hwR] using hδ w hwa.le hwb.le
      _ = Real.exp (δ * Real.exp (d * R) + B * Real.exp (c * R) + Real.log A) := by
          rw [abs_of_pos hR₀, Real.exp_add, Real.exp_add, Real.exp_log hA₀]
          ring
      _ ≤ M' := hR
  /- Finally, apply the maximum modulus principle on the rectangle `(a, b) × (T, R)`. -/
  have hgd : Differentiable ℂ (g ε) := by
    simp only [hg, hu]
    fun_prop
  have hdU : DiffContOnCl ℂ (fun w => g ε w • f w) (Ioo a b ×ℂ Ioo T R) :=
    (hgd.diffContOnCl.smul hd).mono fun w hw => mem_reProdIm.2 ⟨hw.1, hw.2.1⟩
  have hzU : z ∈ closure (Ioo a b ×ℂ Ioo T R) := by
    rw [closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hTR.ne]
    exact ⟨⟨hza.le, hzb.le⟩, ⟨hzT.le, hzR.le⟩⟩
  refine norm_le_of_forall_mem_frontier_norm_le
    ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)) hdU (fun w hw => ?_) hzU
  rw [frontier_reProdIm, closure_Ioo hab.ne, frontier_Ioo hTR, closure_Ioo hTR.ne,
    frontier_Ioo hab] at hw
  simp only [mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff, mem_Icc] at hw
  rcases hw with ⟨⟨hwa, hwb⟩, hwT | hwR⟩ | ⟨hwa | hwb, hwT, hwR⟩
  · exact hside w hwa hwb (hT w hwT hwa hwb)
  · rcases hwa.eq_or_lt with hwa' | hwa'
    · exact hside w hwa hwb (ha w hwa'.symm (by linarith))
    rcases hwb.eq_or_lt with hwb' | hwb'
    · exact hside w hwa hwb (hb w hwb' (by linarith))
    exact htop w hwR hwa' hwb'
  · exact hside w hwa.ge (by linarith) (ha w hwa hwT)
  · exact hside w (by linarith) hwb.le (hb w hwb hwT)

/-- **Phragmén–Lindelöf principle** in the vertical half-strip
`U = Ioo a b ×ℂ Iio T = {w : ℂ | a < re w < b, im w < T}`, the mirror image of
`PhragmenLindelof.upper_vertical_half_strip`. Let `f : ℂ → E` be a function such that

* `f` is differentiable on `U` and continuous on its closure;
* `f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 U] fun w ↦ exp (B * exp (c * |im w|))` for some `B` and
  some `c < π / (b - a)`, that is, `‖f w‖ ≤ A * exp (B * exp (c * |im w|))` on `U` for some `A`
  once `|im w|` is large enough;
* `‖f w‖ ≤ M` on the two vertical sides `re w = a` and `re w = b` (where `im w ≤ T`) and on the
  top edge `im w = T` (where `a ≤ re w ≤ b`).

Then `‖f w‖ ≤ M` on the closed half-strip `{w : ℂ | a ≤ re w ≤ b, im w ≤ T}`. The proof applies
`PhragmenLindelof.upper_vertical_half_strip` to `w ↦ f (-w)`. -/
theorem lower_vertical_half_strip {a b T M : ℝ} {f : ℂ → E}
    (hd : DiffContOnCl ℂ f (Ioo a b ×ℂ Iio T))
    (hgr : ∃ c < Real.pi / (b - a), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (Ioo a b ×ℂ Iio T)]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)))
    (ha : ∀ w : ℂ, w.re = a → w.im ≤ T → ‖f w‖ ≤ M)
    (hb : ∀ w : ℂ, w.re = b → w.im ≤ T → ‖f w‖ ≤ M)
    (hT : ∀ w : ℂ, w.im = T → a ≤ w.re → w.re ≤ b → ‖f w‖ ≤ M) :
    ∀ w : ℂ, a ≤ w.re → w.re ≤ b → w.im ≤ T → ‖f w‖ ≤ M := by
  intro z hza hzb hzT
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
  have H' := upper_vertical_half_strip (f := fun v => f (-v)) hd' hgr'
    (fun w h₁ h₂ => hb (-w) (by simp [h₁]) (by simp; linarith))
    (fun w h₁ h₂ => ha (-w) (by simp [h₁]) (by simp; linarith))
    (fun w h₁ h₂ h₃ => hT (-w) (by simp [h₁]) (by simp; linarith) (by simp; linarith))
  simpa using H' (-z) (by simp; linarith) (by simp; linarith) (by simp; linarith)

end PhragmenLindelof
