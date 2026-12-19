/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Turns of a function with a weighted derivative

If the derivative of `w * d` has the sign of a strictly increasing function and
`w` is positive, the nonpositive values of `d` occupy a single interval, with
strict negativity in its interior. Apply this observation to `d = z'` to
classify the intervals of strict monotonicity of `z` on the half-line.
-/

open Set

private theorem below {d w k L : ℝ → ℝ}
    (dg : ∀ t, 0 < t → HasDerivAt (fun r => w r * d r) (k t * L t) t)
    (hw : ∀ t, 0 < t → 0 < w t) (hk : ∀ t, 0 < t → 0 < k t)
    (hL : StrictMonoOn L (Ioi 0)) {a b t : ℝ} (ha : 0 < a)
    (da : d a ≤ 0) (db : d b ≤ 0) (ht : t ∈ Ioo a b) : d t < 0 := by
  let g := fun t => w t * d t
  have mvt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
      ∃ t ∈ Ioo x y, k t * L t = (g y - g x) / (y - x) :=
    exists_hasDerivAt_eq_slope g (fun t => k t * L t) hxy
      (fun t ht => (dg t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => dg t (hx.trans ht.1))
  have ht0 := ha.trans ht.1
  by_contra! h
  have gt : 0 ≤ g t := mul_nonneg (hw t ht0).le h
  obtain ⟨i, hi, ei⟩ := mvt ha ht.1
  obtain ⟨j, hj, ej⟩ := mvt ht0 ht.2
  have ga : g a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw a ha).le da
  have gb : g b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw b (ht0.trans ht.2)).le db
  have hi0 := ha.trans hi.1
  have hj0 := ht0.trans hj.1
  have li : 0 ≤ L i := by
    apply (mul_nonneg_iff_of_pos_left (hk i hi0)).mp
    rw [ei]
    exact div_nonneg (sub_nonneg.mpr (ga.trans gt)) (sub_nonneg.mpr ht.1.le)
  have lj := li.trans_lt (hL hi0 hj0 (hi.2.trans hj.1))
  have pos := mul_pos (hk j hj0) lj
  rw [ej] at pos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (gb.trans gt))
    (sub_nonneg.mpr ht.2.le))) pos

namespace WantedExt.Biology.MarkerNoBounceRadiationWanted

/-- Suppose `z` has derivative `d` at positive times. If a positive multiple `w * d`
has derivative `k * L` with `k` positive and `L` strictly increasing there, then `z`
strictly decreases between any two distinct positive zeros of `d`, endpoints included. -/
public theorem strictAntiOn_between_stationary (z d w k L : ℝ → ℝ)
    (dz : ∀ t, 0 < t → HasDerivAt z (d t) t)
    (dg : ∀ t, 0 < t → HasDerivAt (fun r => w r * d r) (k t * L t) t)
    (hw : ∀ t, 0 < t → 0 < w t) (hk : ∀ t, 0 < t → 0 < k t)
    (hL : StrictMonoOn L (Ioi 0)) {a b : ℝ} (ha : 0 < a)
    (da : d a = 0) (db : d b = 0) : StrictAntiOn z (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun t ht => (dz t (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro t ht
  rw [(dz t (ha.trans ht.1)).deriv]
  exact below dg hw hk hL ha da.le db.le ht

end WantedExt.Biology.MarkerNoBounceRadiationWanted

namespace MathlibExt.Analysis.Calculus

/-- Let `z` be continuous on the nonnegative half-line with derivative `d` at every
positive time. Suppose there that `w` and `k` are positive, `L` strictly increases and
`(w * d)' = k * L`. Then `z` strictly increases, rises then falls, or rises, falls
and rises. Initial or middle pieces may be singletons. In particular a turn at zero
allows a curve that only falls or falls before rising. No limit at infinity or
right derivative at zero is required. -/
public theorem shape_of_weighted_derivative (z d w k L : ℝ → ℝ)
    (hc : ContinuousOn z (Ici 0)) (dz : ∀ t, 0 < t → HasDerivAt z (d t) t)
    (dg : ∀ t, 0 < t → HasDerivAt (fun r => w r * d r) (k t * L t) t)
    (hw : ∀ t, 0 < t → 0 < w t) (hk : ∀ t, 0 < t → 0 < k t)
    (hL : StrictMonoOn L (Ioi 0)) :
    StrictMonoOn z (Ici 0) ∨
      (∃ a : ℝ, 0 ≤ a ∧ StrictMonoOn z (Icc 0 a) ∧ StrictAntiOn z (Ici a)) ∨
      (∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ StrictMonoOn z (Icc 0 a) ∧
        StrictAntiOn z (Icc a b) ∧ StrictMonoOn z (Ici b)) := by
  let N := {t : ℝ | 0 < t ∧ d t ≤ 0}
  have rise (t : ℝ) (ht : 0 < t) (out : t ∉ N) : 0 < deriv z t := by
    rw [(dz t ht).deriv]
    exact lt_of_not_ge fun h => out ⟨ht, h⟩
  by_cases hn : N.Nonempty
  · have lb : BddBelow N := ⟨0, fun _ h => h.1.le⟩
    have ha : 0 ≤ sInf N := le_csInf hn (fun _ h => h.1.le)
    have first : StrictMonoOn z (Icc 0 (sInf N)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono Icc_subset_Ici_self)
      rw [interior_Icc]
      exact fun t ht => rise t ht.1 fun h => ht.2.not_ge (csInf_le lb h)
    have fall (t : ℝ) (ht : sInf N < t) (right : ∃ b ∈ N, t < b) : deriv z t < 0 := by
      obtain ⟨a, hx, ax⟩ := exists_lt_of_csInf_lt hn ht
      obtain ⟨b, hy, by'⟩ := right
      rw [(dz t (ha.trans_lt ht)).deriv]
      exact below dg hw hk hL hx.1 hx.2 hy.2 ⟨ax, by'⟩
    by_cases bd : BddAbove N
    · have hab := csInf_le_csSup hn lb bd
      refine Or.inr (Or.inr ⟨sInf N, sSup N, ha, hab, first, ?_, ?_⟩)
      · apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)))
        rw [interior_Icc]
        exact fun t ht => fall t ht.1 (exists_lt_of_lt_csSup hn ht.2)
      · have hb := ha.trans hab
        apply strictMonoOn_of_deriv_pos (convex_Ici _) (hc.mono (Ici_subset_Ici.mpr hb))
        rw [interior_Ici]
        exact fun t ht => rise t (hb.trans_lt ht) fun h => not_le.mpr ht (le_csSup bd h)
    · refine Or.inr (Or.inl ⟨sInf N, ha, first, ?_⟩)
      apply strictAntiOn_of_deriv_neg (convex_Ici _) (hc.mono (Ici_subset_Ici.mpr ha))
      rw [interior_Ici]
      intro t ht
      apply fall t ht
      by_contra! no
      exact bd ⟨t, fun b h => no b h⟩
  · left
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hc
    rw [interior_Ici]
    exact fun t ht => rise t ht fun h => hn ⟨t, h⟩

end MathlibExt.Analysis.Calculus
