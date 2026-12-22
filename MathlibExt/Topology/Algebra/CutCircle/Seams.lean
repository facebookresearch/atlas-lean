/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.CutCircle.Representatives
import Mathlib.Tactic

/-!
# Signed affine crossings of the cut
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.CutCircle

local notation "W" => Ico (0 : ℝ) 1

def wrapped (k c : ℝ) (x : W) : W :=
  ⟨Int.fract (k * x.val + c), Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma wrapped_read (k c : ℝ) (x : W) : (wrapped k c x).val = Int.fract (k * x.val + c) := by rfl

private lemma seam_jump {l : Filter ℝ} [l.NeBot] {k c x : ℝ} {n : ℤ}
    (atx : Tendsto id l (𝓝[W] x)) (crossing : Tendsto (fun u : ℝ => k * u + c) l (𝓝[<] (n: ℝ)))
    (seam : k * x + c = n) : ¬ ContinuousWithinAt (fun u => Int.fract (k * u + c)) W x := by
  intro cont
  have atOne := (tendsto_fract_left' (α := ℝ) n).comp crossing
  have atZero := cont.tendsto.comp atx
  change Tendsto (fun u => Int.fract (k * u + c)) l (𝓝 (Int.fract (k * x + c))) at atZero
  rw [seam, Int.fract_intCast] at atZero; exact one_ne_zero (tendsto_nhds_unique atOne atZero)

private lemma positive_left {k c x : ℝ} (hk : 0 < k) (hx : x ∈ W) (pos : 0 < x) {n : ℤ}
    (seam : k * x + c = n) : ¬ ContinuousWithinAt (fun u => Int.fract (k * u + c)) W x := by
  apply seam_jump (l := 𝓝[<] x) _ _ seam
  · exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
      Ico_mem_nhdsLT_of_mem ⟨pos, hx.2.le⟩⟩
  · apply tendsto_nhdsWithin_iff.mpr; constructor
    · rw [← seam]; exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt
        |>.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Iio x)] with u hu
      change k * u + c < n; rw [← seam]; exact by linarith [mul_lt_mul_of_pos_left hu hk]

private lemma negative_right {k c x : ℝ} (hk : k < 0) (hx : x ∈ W) {n : ℤ}
    (seam : k * x + c = n) : ¬ ContinuousWithinAt (fun u => Int.fract (k * u + c)) W x := by
  apply seam_jump (l := 𝓝[>] x) _ _ seam
  · apply tendsto_nhdsWithin_iff.mpr; refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hx.2] with u hu; exact ⟨hx.1.trans hu.1.le, hu.2⟩
  · apply tendsto_nhdsWithin_iff.mpr; constructor
    · rw [← seam]; exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt
        |>.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi x)] with u hu
      change k * u + c < n; rw [← seam]; exact by linarith [mul_lt_mul_of_neg_left hu hk]

/-- **A wrapped affine map breaks at an integral crossing approached from below.**
For $x\in[0,1)$ consider $x\mapsto\{kx+c\}$ in the usual interval topology, with real slope
and intercept and fractional part in $[0,1)$. It is continuous at $x$ exactly when the slope
is zero, the affine value is not integral, or $x=0$ and the slope is positive. At an integral
value in the last case the one available side approaches the seam continuously.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27x, Problem 27.9x, printed p. 147, for the half-open interval model and its question about
the group topology. The result here is derived. -/
theorem affine_locus (k c : ℝ) (x : W) : ContinuousAt (wrapped k c) x ↔
    k = 0 ∨ (∀ n : ℤ, k * x.val + c ≠ n) ∨ (x.val = 0 ∧ 0 < k) := by
  rw [IsInducing.subtypeVal.continuousAt_iff]
  change ContinuousAt ((W : Set ℝ).domRestrict (fun u => Int.fract (k * u + c))) x ↔ _
  rw [← continuousWithinAt_iff_continuousAt_domRestrict _ x.property]
  have ca : Continuous (fun u : ℝ => k * u + c) := by fun_prop
  have good (out : k * x.val + c ≠ ⌊k * x.val + c⌋) :
      ContinuousAt (fun u => Int.fract (k * u + c)) x.val :=
    (continuousAt_fract out).comp (f := fun u : ℝ => k * u + c) ca.continuousAt
  constructor
  · intro hc; apply or_iff_not_imp_left.mpr; intro z
    apply or_iff_not_imp_left.mpr; intro regular
    push Not at regular; obtain ⟨n, norm⟩ := regular
    have pos : 0 < k :=
      lt_of_le_of_ne (le_of_not_gt fun neg => negative_right neg x.property norm hc) (Ne.symm z)
    have nonpos := le_of_not_gt fun p => positive_left pos x.property p norm hc
    exact ⟨le_antisymm nonpos x.property.1, pos⟩
  · rintro (rfl | out | ⟨zero, pos⟩)
    · simp [continuousWithinAt_const]
    · exact (good (out _)).continuousWithinAt
    · by_cases seam : c = (⌊c⌋:ℝ)
      · change Tendsto (fun u => Int.fract (k * u + c)) (𝓝[W] x.val) (𝓝 (Int.fract (k * x.val + c)))
        have fz : Int.fract c = 0 := Int.fract_eq_zero_iff.mpr ⟨_, seam.symm⟩
        rw [zero, mul_zero, zero_add, fz]
        apply (tendsto_fract_right' (α := ℝ) ⌊c⌋).comp; apply tendsto_nhdsWithin_iff.mpr
        constructor
        · rw [← seam]; simpa only [mul_zero, zero_add] using
            (ca.continuousWithinAt (x := 0) (s := W)).tendsto
        · filter_upwards [self_mem_nhdsWithin (s := W)] with u hu
          change (⌊c⌋:ℝ) ≤ k * u + c; rw [← seam]; linarith [mul_nonneg pos.le hu.1]
      · exact (good (by simpa [zero] using seam)).continuousWithinAt

end Topology.CutCircle
