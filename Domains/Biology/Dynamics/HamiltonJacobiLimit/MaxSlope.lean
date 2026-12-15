/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Order.Filter.Finite

/-!
# Growth of a finite maximum from the slopes at maximizing indices

Draft. If finitely many continuous functions have right derivatives, and at every time the right
derivative of every maximizing function is at most `C`, then the maximum grows at rate at most
`C`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Filter Topology Set

namespace MaxSlope

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The maximum of a finite family. -/
noncomputable def fmax (f : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => f i t

theorem le_fmax (f : ι → ℝ → ℝ) (i : ι) (t : ℝ) : f i t ≤ fmax f t :=
  Finset.le_sup' (fun i => f i t) (Finset.mem_univ i)

theorem exists_eq_fmax (f : ι → ℝ → ℝ) (t : ℝ) : ∃ i, f i t = fmax f t := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => f i t
  exact ⟨i, hi.symm⟩

theorem continuousOn_fmax {f : ι → ℝ → ℝ} {s : Set ℝ} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fmax f) s := by
  have : fmax f = Finset.univ.sup' Finset.univ_nonempty fun i => f i := by
    funext t; simp [fmax, Finset.sup'_apply]
  rw [this]
  exact ContinuousOn.finset_sup' Finset.univ_nonempty fun i _ => hf i

/-- **The maximum grows at most at the largest slope among maximizers.** -/
theorem fmax_le {f s : ι → ℝ → ℝ} {a b C : ℝ} (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hderiv : ∀ i, ∀ t ∈ Ico a b, HasDerivWithinAt (f i) (s i t) (Ici t) t)
    (hC : ∀ t ∈ Ico a b, ∀ i, f i t = fmax f t → s i t ≤ C) :
    ∀ t ∈ Icc a b, fmax f t ≤ fmax f a + C * (t - a) := by
  intro t ht
  refine image_le_of_liminf_slope_right_le_deriv_boundary (B' := fun _ => C)
    (B := fun t => fmax f a + C * (t - a)) (continuousOn_fmax hf) (by simp)
    ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
      ).continuousOn) (fun x _ => ?_) ?_ ht
  · exact (((hasDerivAt_id x).sub_const a).const_mul C).const_add _ |>.hasDerivWithinAt
      |>.congr_deriv (by ring)
  · intro x hx r hr
    have hxr : ∀ᶠ z in 𝓝[>] x, x < z := self_mem_nhdsWithin
    have hev : ∀ i, ∀ᶠ z in 𝓝[>] x, f i z - fmax f x < r * (z - x) := by
      intro i
      by_cases hi : f i x = fmax f x
      · have hsi := hC x hx i hi
        have hd := (hderiv i x hx).Ioi_of_Ici.limsup_slope_le' (lt_irrefl x)
          (lt_of_le_of_lt hsi hr)
        filter_upwards [hd, hxr] with z hz hzx
        rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hzx)] at hz
        rw [← hi]; linarith
      · have hlt : f i x - fmax f x < 0 := by
          have := le_fmax f i x
          exact sub_neg.2 (lt_of_le_of_ne this hi)
        have hmem : Icc a b ∈ 𝓝[>] x :=
          mem_of_superset (Ioc_mem_nhdsGT hx.2) fun z hz => ⟨hx.1.trans hz.1.le, hz.2⟩
        have hcont : ContinuousWithinAt (f i) (Ioi x) x :=
          ((hf i) x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin hmem
        have htend : Tendsto (fun z => (f i z - fmax f x) - r * (z - x)) (𝓝[>] x)
            (𝓝 ((f i x - fmax f x) - r * (x - x))) :=
          ((hcont.sub continuousWithinAt_const).sub (continuousWithinAt_const.mul
            (continuousWithinAt_id.sub continuousWithinAt_const))).tendsto
        rw [sub_self, mul_zero, sub_zero] at htend
        filter_upwards [htend (Iio_mem_nhds hlt)] with z hz
        have hz' : (f i z - fmax f x) - r * (z - x) < 0 := hz
        linarith
    have hall := Filter.eventually_all.2 hev
    refine (hall.and hxr).frequently.mono fun z ⟨hz, hzx⟩ => ?_
    obtain ⟨i, hi⟩ := exists_eq_fmax f z
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hzx), ← hi]
    exact hz i

end MaxSlope

end WantedExt.Biology.HamiltonJacobiLimitWanted
