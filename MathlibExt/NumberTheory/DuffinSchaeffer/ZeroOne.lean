/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.ApproxSet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.NumberTheory.WellApproximable

/-!
# Gallagher's zero-one law for the Duffin–Schaeffer limsup set

If $\psi \ge 0$ and $\psi(q)/q \to 0$, the set of $\alpha \in [0, 1]$ lying in infinitely many
of the sets $\mathcal{A}_q(\psi)$ has Lebesgue measure $0$ or $1$: a form of Lemma 5.1
(Gallagher's zero-one law) of D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer
conjecture*, Ann. of Math. 192 (2020), under the hypothesis $\psi(q)/q \to 0$, after
P. X. Gallagher, *Approximation by reduced fractions*, J. Math. Soc. Japan 13 (1961).

## Main results

* `volume_limsupSet_eq_zero_or_one`: the zero-one law, deduced from Mathlib's
  `AddCircle.addWellApproximable_ae_empty_or_univ`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open MeasureTheory

open Filter Topology in
/-- **Gallagher's zero-one law for $\mathcal{A}$** (a form of Koukoulopoulos–Maynard Lemma 5.1
under $\psi(q)/q \to 0$, after P. X. Gallagher, *Approximation by reduced fractions*, J. Math.
Soc. Japan 13 (1961)). If
$\psi \ge 0$ and $\psi(q)/q \to 0$, the limsup set of $\psi$ has Lebesgue measure $0$ or $1$.
The proof transports Gallagher's ergodic theorem
(`AddCircle.addWellApproximable_ae_empty_or_univ`, with radii $\delta_q = \psi(q)/q$) from the
unit circle to $[0, 1]$: the open neighbourhoods of the points of order $q$ on the circle and
the closed intervals of $\mathcal{A}_q$ differ only by the endpoints $a/q \pm \psi(q)/q$, by
$0$ and $1$, and, for a fixed $\alpha \in (0, 1)$, by the finitely many $q$ with
$\psi(q)/q \ge \min(\alpha, 1 - \alpha)$. -/
theorem volume_limsupSet_eq_zero_or_one (ψ : ℕ → ℝ) (h0 : ∀ q, 0 ≤ ψ q)
    (h : Filter.Tendsto (fun q ↦ ψ q / q) Filter.atTop (nhds 0)) :
    volume (limsupSet ψ) = 0 ∨ volume (limsupSet ψ) = 1 := by
  set δ : ℕ → ℝ := fun n ↦ ψ n / n with hδdef
  have hδ : Tendsto δ atTop (𝓝 0) := h
  set W := addWellApproximable UnitAddCircle δ with hW
  set C : Set ℝ := {0, 1} ∪ ⋃ q : ℕ, ⋃ a : ℕ, {(a : ℝ) / q - ψ q / q, (a : ℝ) / q + ψ q / q}
    with hC
  have hCc : C.Countable :=
    (Set.toFinite _).countable.union (Set.countable_iUnion fun q ↦ Set.countable_iUnion fun a ↦
      (Set.toFinite _).countable)
  have hCae : ∀ᵐ y : ℝ, y ∉ C := measure_eq_zero_iff_ae_notMem.1 (hCc.measure_zero _)
  -- from the closed intervals to the open neighbourhoods on the circle
  have hfwd : ∀ y, y ∈ limsupSet ψ → y ∉ C → (y : UnitAddCircle) ∈ W := by
    intro y hy hyC
    rw [hW, UnitAddCircle.mem_addWellApproximable_iff]
    refine Set.Infinite.mono ?_ hy
    intro q hq
    simp only [Set.mem_ofPred_eq] at hq ⊢
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp [approxSet_zero] at hq
    simp only [approxSet, Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Finset.mem_filter,
      Finset.mem_range, Metric.mem_closedBall, Real.dist_eq] at hq
    obtain ⟨_, a, ⟨ha, hcop⟩, hd⟩ := hq
    have hne : |y - a / q| ≠ ψ q / q := by
      intro h
      rw [abs_eq (div_nonneg (h0 q) (Nat.cast_nonneg q))] at h
      apply hyC
      refine Or.inr (Set.mem_iUnion.2 ⟨q, Set.mem_iUnion.2 ⟨a, ?_⟩⟩)
      rcases h with h | h
      · exact Or.inr (Set.mem_singleton_iff.2 (by linarith))
      · exact Or.inl (by linarith)
    have hlt : |y - a / q| < δ q := lt_of_le_of_ne hd hne
    rcases Nat.lt_or_ge a q with haq | haq
    · refine ⟨a, haq, hcop, ?_⟩
      rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq]
      refine lt_of_le_of_lt ?_ hlt
      simpa using round_le (y - a / q) 0
    · obtain rfl : a = q := by omega
      obtain rfl : a = 1 := (Nat.coprime_self _).1 hcop
      refine ⟨0, Nat.one_pos, by simp, ?_⟩
      rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq]
      refine lt_of_le_of_lt ?_ hlt
      simpa using round_le y 1
  -- from the circle back to the closed intervals, for `y ∈ (0, 1)`
  have hrev : ∀ y ∈ Set.Ioo (0 : ℝ) 1, (y : UnitAddCircle) ∈ W → y ∈ limsupSet ψ := by
    intro y hyI hy
    rw [hW, UnitAddCircle.mem_addWellApproximable_iff] at hy
    have hpos : 0 < min y (1 - y) := lt_min hyI.1 (by linarith [hyI.2])
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hpos))
    refine Set.Infinite.mono ?_ (hy.sdiff (Set.finite_Iio N0))
    rintro n ⟨⟨m, hmn, hg, hlt⟩, hnN⟩
    simp only [Set.mem_Iio, not_lt] at hnN
    have hδn := hN0 n hnN
    simp only [Set.mem_ofPred_eq]
    rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq] at hlt
    set k := round (y - m / n) with hk
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le m).trans_lt hmn
    have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hmn' : (m : ℝ) / n < 1 := by rw [div_lt_one hn0]; linarith
    have hmn0 : (0 : ℝ) ≤ m / n := div_nonneg hm0 hn0.le
    have habs := abs_lt.1 (hlt.trans hδn)
    have hy1 := min_le_left y (1 - y)
    have hy2 := min_le_right y (1 - y)
    have hk0 : k = 0 := by
      by_contra hc
      rcases lt_or_gt_of_ne hc with hc | hc
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        linarith [habs.2]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        linarith [habs.1]
    rw [hk0, Int.cast_zero, sub_zero] at hlt
    simp only [approxSet, Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Finset.mem_filter,
      Finset.mem_range, Metric.mem_closedBall, Real.dist_eq]
    exact ⟨Set.Ioo_subset_Icc_self hyI, m, ⟨by omega, hg⟩, hlt.le⟩
  have hmp := UnitAddCircle.measurePreserving_mk 0
  rcases AddCircle.addWellApproximable_ae_empty_or_univ (T := 1) δ hδ with h | h
  · left
    have h' := (ae_restrict_iff' measurableSet_Ioc).1 (hmp.quasiMeasurePreserving.ae h)
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hCae, h'] with y hyC hy hyL
    have hyI := limsupSet_subset_Icc ψ hyL
    have hy0 : y ≠ 0 := fun h0 ↦ hyC (Or.inl (Or.inl h0))
    exact hy ⟨lt_of_le_of_ne hyI.1 (Ne.symm hy0), by simpa using hyI.2⟩ (hfwd y hyL hyC)
  · right
    have h' := (ae_restrict_iff' measurableSet_Ioc).1 (hmp.quasiMeasurePreserving.ae h)
    refine le_antisymm ?_ ?_
    · calc volume (limsupSet ψ) ≤ volume (Set.Icc (0 : ℝ) 1) :=
            measure_mono (limsupSet_subset_Icc ψ)
        _ = 1 := by simp [Real.volume_Icc]
    · calc (1 : ENNReal) = volume (Set.Ioc (0 : ℝ) 1) := by simp [Real.volume_Ioc]
        _ ≤ volume (limsupSet ψ) := by
          refine measure_mono_ae ?_
          filter_upwards [h', hCae] with y hy hyC hyI
          have hy1 : y ≠ 1 := fun h1 ↦ hyC (Or.inl (Or.inr h1))
          exact hrev y ⟨hyI.1, lt_of_le_of_ne hyI.2 hy1⟩ (hy (by simpa using hyI))

end MathlibExt.NumberTheory.DuffinSchaeffer
