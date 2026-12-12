/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# A Borel set of prescribed symmetric density at the origin

Use endpoints $1/(n+1)$ and retain the desired fraction of each consecutive interval. The mass
up to each endpoint is exact; between endpoints the error is bounded by their spacing, which
is quadratic in the radius. Reflection transfers the same estimate to centered intervals.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal Pointwise

namespace MeasureTheory

private lemma one_sided_density_set {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioc 0 1 ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, |volume.real (T ∩ Icc 0 r) - α * r| ≤ 2 * r ^ 2 := by
  classical
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hm : Antitone a := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ) + 1)
      (by exact_mod_cast Nat.succ_le_succ hij)
  have hlim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b (n : ℕ) := a (n + 1) + α * (a n - a (n + 1))
  have hb (n : ℕ) : b n ∈ Icc (a (n + 1)) (a n) := by
    have h := sub_nonneg.mpr (hm (Nat.le_succ n))
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hα.1 h)
    · dsimp [b]; nlinarith [mul_nonneg (sub_nonneg.mpr hα.2) h]
  let J (n : ℕ) := Ioc (a (n + 1)) (b n)
  let T := ⋃ n, J n
  have hT : MeasurableSet T := .iUnion fun _ ↦ measurableSet_Ioc
  have hsub (n : ℕ) : J n ⊆ Ioc (a (n + 1)) (a n) := Ioc_subset_Ioc_right (hb n).2
  have he (n : ℕ) : T ∩ Ioc (a (n + 1)) (a n) = J n := by
    refine Subset.antisymm ?_ fun x hx ↦ ⟨mem_iUnion.mpr ⟨n, hx⟩, hsub n hx⟩
    rintro x ⟨hT, hx⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hT
    rcases lt_trichotomy k n with h | rfl | h
    · exact False.elim ((not_lt_of_ge (hx.2.trans (hm h))) (hsub k hk).1)
    · exact hk
    · exact False.elim ((not_lt_of_ge ((hsub k hk).2.trans (hm h))) hx.1)
  let m (r : ℝ) := volume.real (T ∩ Icc 0 r)
  have hfin (r : ℝ) : volume (Icc (0 : ℝ) r) ≠ ∞ := by simp [Real.volume_Icc]
  have hfinT (r : ℝ) : volume (T ∩ Icc 0 r) ≠ ∞ :=
    ne_top_of_le_ne_top (hfin r) (measure_mono inter_subset_right)
  have hmn : Monotone m := fun _ s hrs ↦
    measureReal_mono (inter_subset_inter_right _ (Icc_subset_Icc_right hrs)) (hfinT s)
  have hmb (n : ℕ) : m (a n) ≤ a n := by
    have H := measureReal_mono (μ := volume) (inter_subset_right (s := T)) (hfin (a n))
    simpa [Real.volume_real_Icc_of_le (ha n).le] using H
  have hstep (n : ℕ) : m (a n) = m (a (n+1)) + α * (a n - a (n+1)) := by
    have hu := Icc_union_Ioc_eq_Icc (ha (n+1)).le (hm (Nat.le_succ n))
    change volume.real (T ∩ Icc 0 (a n)) = _
    rw [← hu, inter_union_distrib_left, he]
    have hd : Disjoint (T ∩ Icc 0 (a (n+1))) (J n) := disjoint_left.mpr
      fun x hx hJ ↦ hx.2.2.not_gt (hsub n hJ).1
    have hfinJ : volume (J n) ≠ ∞ := by simp [J, Real.volume_Ioc]
    rw [measureReal_union hd measurableSet_Ioc (hfinT _) hfinJ,
      Real.volume_real_Ioc_of_le (hb n).1]
    dsimp [m, b]; ring
  have hconst (n : ℕ) : m (a n) - α * a n = m (a 0) - α * a 0 := by
    induction n with
    | zero => rfl
    | succ n ih => linarith [hstep n]
  have hm0 := squeeze_zero (fun n ↦ measureReal_nonneg (μ := volume) (s := T ∩ Icc 0 (a n)))
    hmb hlim
  have hzero : m (a 0) - α * a 0 = 0 := by
    have H : Tendsto (fun n : ℕ ↦ m (a n) - α * a n) atTop (𝓝 (m (a 0) - α * a 0)) := by
      convert (tendsto_const_nhds (x := m (a 0) - α * a 0) (f := (atTop : Filter ℕ))) using 1
      funext n; exact hconst n
    exact tendsto_nhds_unique H (by simpa [m] using hm0.sub (hlim.const_mul α))
  have hexact (n : ℕ) : m (a n) = α * a n := sub_eq_zero.mp ((hconst n).trans hzero)
  refine ⟨T, hT, ?_, fun r hr ↦ ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact ⟨(ha _).trans (hsub k hk).1, (hsub k hk).2.trans (by simpa [a] using hm (Nat.zero_le k))⟩
  · obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hr.1).exists
    have hex : ∃ k, a k < r := ⟨n, hn⟩
    have hfirst : a (Nat.find hex) < r := Nat.find_spec hex
    have hN : Nat.find hex ≠ 0 := by
      intro h; rw [h] at hfirst
      exact hr.2.not_gt (by simpa [a] using hfirst)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have hL : a (k+1) ≤ r := (by simpa only [hk] using Nat.find_spec hex : a (k+1) < r).le
    have hR : r ≤ a k := not_lt.mp (Nat.find_min hex (by omega : k < Nat.find hex))
    have hs : a k - a (k+1) = a k * a (k+1) := by dsimp [a]; push_cast; field_simp; ring
    have hratio : a k ≤ 2 * a (k+1) := by
      dsimp [a]; push_cast; field_simp; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hw : a k - a (k+1) ≤ 2 * r ^ 2 := by
      rw [hs]
      nlinarith [mul_le_mul (hratio.trans (by linarith)) hL (ha _).le (by linarith : 0 ≤ 2 * r)]
    have H1 := hmn hL
    have H2 := hmn hR
    rw [hexact] at H1 H2
    change |m r - α * r| ≤ _
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg hα.1 (sub_nonneg.mpr hR),
        mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hL)]
    · nlinarith [mul_nonneg hα.1 (sub_nonneg.mpr hL),
        mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hR)]

/-- **Every density from zero to one occurs at the origin for a symmetric Borel set.**
For each $0\le α\le 1$, there exists a symmetric Borel subset $E$ of $[-1,1]$ for which the
fraction of $[-r,r]$ occupied by $E$ differs from $α$ by at most $2r$ whenever $0<r\le1$.
Consequently that fraction tends to $α$ as $r$ tends to zero from above.

Source: the existence question for $0<α<1$ is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §14.6, Exercise 14.12, p. 139,
<https://draft-r-bass-scholar.media.uconn.edu/wp-content/uploads/sites/3926/2024/12/real-analysis-for-graduate-students_version-50_accessible.pdf>.
The hint on p. 440 fills a fixed fraction of each cell of a subdivided dyadic shell and reflects
the resulting set. Here consecutive reciprocal integers form the cells instead; exact mass at
their endpoints gives the stated error bound, including the endpoint densities. -/
theorem exists_symmetric_borel_set_prescribed_density {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc (-1) 1 ∧ -E = E ∧
      (∀ r ∈ Ioc (0 : ℝ) 1, |volume.real (E ∩ Icc (-r) r) / (2 * r) - α| ≤ 2 * r) ∧
      Tendsto (fun r : ℝ ↦ volume.real (E ∩ Icc (-r) r) / (2 * r)) (𝓝[>] 0) (𝓝 α) := by
  obtain ⟨T, hT, hsub, hw⟩ := one_sided_density_set hα
  let E := T ∪ -T
  have heven : -E = E := by ext x; simp [E, or_comm]
  have H (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      |volume.real (E ∩ Icc (-r) r) / (2 * r) - α| ≤ 2 * r := by
    let P := T ∩ Icc 0 r
    have hP : MeasurableSet P := hT.inter measurableSet_Icc
    have hfin : volume P ≠ ∞ := ne_top_of_le_ne_top (by simp [Real.volume_Icc] :
      volume (Icc (0 : ℝ) r) ≠ ∞) (measure_mono inter_subset_right)
    have hd : Disjoint P (-P) := disjoint_left.mpr fun x hx hx' ↦ by
      exact (hsub (mem_neg.mp hx').1).1.not_ge (by linarith [(hsub hx.1).1])
    have he : E ∩ Icc (-r) r = P ∪ -P := by
      ext x
      change (x ∈ T ∨ -x ∈ T) ∧ -r ≤ x ∧ x ≤ r ↔
        (x ∈ T ∧ 0 ≤ x ∧ x ≤ r) ∨ (-x ∈ T ∧ 0 ≤ -x ∧ -x ≤ r)
      constructor
      · rintro ⟨ht | ht, hl, hu⟩
        · exact Or.inl ⟨ht, (hsub ht).1.le, hu⟩
        · exact Or.inr ⟨ht, (hsub ht).1.le, by linarith⟩
      · rintro (⟨ht, hl, hu⟩ | ⟨ht, hl, hu⟩)
        · exact ⟨Or.inl ht, by linarith [hr.1], hu⟩
        · exact ⟨Or.inr ht, by linarith, by linarith [hr.1]⟩
    have hneg : volume.real (-P) = volume.real P := congrArg ENNReal.toReal (volume.measure_neg P)
    rw [he, measureReal_union hd hP.neg hfin (by rwa [volume.measure_neg]), hneg]
    have hr0 : 0 < r := hr.1
    have hid : (volume.real P + volume.real P) / (2 * r) - α = (volume.real P - α * r) / r := by
      field_simp; ring
    rw [hid, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
    simpa only [pow_two, mul_assoc] using hw r hr
  refine ⟨E, hT.union hT.neg, ?_, heven, H, ?_⟩
  · rintro x (hx | hx)
    · exact ⟨by linarith [(hsub hx).1], (hsub hx).2⟩
    · have h := hsub (mem_neg.mp hx)
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (g := fun r : ℝ ↦ 2 * r) ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
      exact H r hr
    · have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.const_mul 2

end MeasureTheory
