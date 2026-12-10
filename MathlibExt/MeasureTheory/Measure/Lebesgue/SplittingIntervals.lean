/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-!
# A Borel set splitting every interval in positive measure

Inside each member of a countable basis we reserve two compact sets of positive measure, one
for each side of a partition. All the compact sets avoid the rationals, so any finite union
still leaves room in each nonempty open set for the next reservation.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, §4B, 4.25–4.26, pp. 113–114
(https://measure.axler.net/).
-/

public section

open Set MeasureTheory TopologicalSpace

namespace Real

/-- **Positive compact subsets avoiding countably many points.** Given a nonempty open set
$U\subseteq\mathbb R$ and a countable set $D\subseteq\mathbb R$, there is a compact subset
of $U\setminus D$ of positive Lebesgue measure.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, §4B, 4.26 (inside the proof of
4.25), p. 114 (https://measure.axler.net/); the book asks for a closed subset avoiding the
rationals, and the compact form avoiding any countable set is derived here. -/
theorem exists_compact_pos_subset_sdiff_countable {U D : Set ℝ} (ho : IsOpen U)
    (hne : U.Nonempty) (hD : D.Countable) : ∃ K ⊆ U \ D, IsCompact K ∧ 0 < volume K := by
  apply (ho.measurableSet.diff hD.measurableSet).exists_lt_isCompact
  rw [measure_sdiff_null (hD.measure_zero volume)]
  exact ho.measure_pos volume hne

private structure Reservation where
  left : Set ℝ
  right : Set ℝ
  compact_left : IsCompact left
  compact_right : IsCompact right
  disj : Disjoint left right
  noRat_left : ∀ q : ℚ, (q : ℝ) ∉ left
  noRat_right : ∀ q : ℚ, (q : ℝ) ∉ right

private def emptyReservation : Reservation :=
  ⟨∅, ∅, isCompact_empty, isCompact_empty, disjoint_empty _ , by simp, by simp⟩

private lemma exists_extension (S : Reservation) (U : Set ℝ) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ T : Reservation, S.left ⊆ T.left ∧ S.right ⊆ T.right ∧
      0 < volume (U ∩ T.left) ∧ 0 < volume (U ∩ T.right) := by
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho hne
  let D := range ((↑) : ℚ → ℝ)
  have hD : D.Countable := countable_range _
  obtain ⟨L, hL, hLc, hLpos⟩ := exists_compact_pos_subset_sdiff_countable
    (ho.sdiff S.compact_right.isClosed) ⟨_, hq, S.noRat_right q⟩ hD
  have hLq (q : ℚ) : (q : ℝ) ∉ L := fun h ↦ (hL h).2 (mem_range_self q)
  obtain ⟨R, hR, hRc, hRpos⟩ := exists_compact_pos_subset_sdiff_countable
    (ho.sdiff (S.compact_left.union hLc).isClosed)
    ⟨_, hq, fun h ↦ h.elim (S.noRat_left q) (hLq q)⟩ hD
  refine ⟨⟨S.left ∪ L, S.right ∪ R, S.compact_left.union hLc, S.compact_right.union hRc,
    ?_, fun t h ↦ h.elim (S.noRat_left t) (hLq t),
    fun t h ↦ h.elim (S.noRat_right t) (fun ht ↦ (hR ht).2 (mem_range_self t))⟩,
    subset_union_left, subset_union_left, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro x hx (hx' | hx')
    · exact hx.elim (fun h ↦ Set.disjoint_left.mp S.disj h hx') (fun h ↦ (hL h).1.2 hx')
    · exact (hR hx').1.2 hx
  · exact hLpos.trans_le (measure_mono fun x hx ↦ ⟨(hL hx).1.1, Or.inr hx⟩)
  · exact hRpos.trans_le (measure_mono fun x hx ↦ ⟨(hR hx).1.1, Or.inr hx⟩)

/-- **A union of compact sets splitting all open sets.** There exists a sequence of compact
sets $K_n\subseteq\mathbb R$ such that every nonempty open set has positive Lebesgue measure
both inside and outside $\bigcup_n K_n$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, §4B, proof of 4.25, p. 114
(https://measure.axler.net/); the book builds the set for bounded open intervals, and the
version for all nonempty open sets is derived here. -/
theorem exists_compact_seq_splitting_open :
    ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n)) ∧ ∀ U : Set ℝ, IsOpen U → U.Nonempty →
      0 < volume (U ∩ ⋃ n, K n) ∧ 0 < volume (U \ ⋃ n, K n) := by
  classical
  obtain ⟨B, hc, hempty, hB⟩ := exists_countable_basis ℝ
  have hBn : B.Nonempty := by
    obtain ⟨V, hV, _⟩ := hB.exists_nonempty_subset Set.univ_nonempty isOpen_univ
    exact ⟨V, hV⟩
  obtain ⟨U, rfl⟩ := hc.exists_eq_range hBn
  have hU (n : ℕ) : (U n).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun h ↦ hempty ⟨n, h⟩)
  choose next hnext using fun n (S : Reservation) ↦
    exists_extension S (U n) (hB.isOpen (mem_range_self n)) (hU n)
  let S : ℕ → Reservation := Nat.rec emptyReservation next
  have step (n : ℕ) := hnext n (S n)
  have hL : Monotone (fun n ↦ (S n).left) := monotone_nat_of_le_succ fun n ↦ (step n).1
  have hR : Monotone (fun n ↦ (S n).right) := monotone_nat_of_le_succ fun n ↦ (step n).2.1
  refine ⟨fun n ↦ (S n).left, fun n ↦ (S n).compact_left, ?_⟩
  intro V ho hn
  obtain ⟨_, ⟨n, rfl⟩, _, hUV⟩ := hB.exists_nonempty_subset hn ho
  constructor
  · exact (step n).2.2.1.trans_le (measure_mono
      (inter_subset_inter hUV (subset_iUnion (fun k ↦ (S k).left) (n + 1))))
  · apply (step n).2.2.2.trans_le (measure_mono ?_)
    rintro x ⟨hx, hxr⟩
    refine ⟨hUV hx, ?_⟩
    intro h
    obtain ⟨m, hm⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (S (max m (n + 1))).disj (hL (le_max_left ..) hm)
      (hR (le_max_right ..) hxr)

/-- **A Borel set occupying a proper positive share of every interval.** There exists a Borel
set $E\subseteq\mathbb R$ such that for every $a<b$, the Lebesgue measure of
$E\cap(a,b)$ is positive and strictly less than the length of $(a,b)$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, §4B, 4.25, p. 113
(https://measure.axler.net/). -/
theorem exists_borel_inter_Ioo_pos_lt : ∃ E : Set ℝ, MeasurableSet E ∧ ∀ a b : ℝ, a < b →
    0 < volume (E ∩ Ioo a b) ∧ volume (E ∩ Ioo a b) < volume (Ioo a b) := by
  obtain ⟨K, hc, hsplit⟩ := exists_compact_seq_splitting_open
  let E := ⋃ n, K n
  have hm : MeasurableSet E := MeasurableSet.iUnion fun n ↦ (hc n).isClosed.measurableSet
  refine ⟨E, hm, fun a b hab ↦ ?_⟩
  obtain ⟨hin, hout⟩ := hsplit (Ioo a b) isOpen_Ioo (nonempty_Ioo.mpr hab)
  rw [inter_comm]
  refine ⟨hin, ?_⟩
  calc
    _ < volume (Ioo a b ∩ E) + volume (Ioo a b \ E) :=
      ENNReal.lt_add_right (measure_inter_lt_top_of_left_ne_top measure_Ioo_lt_top.ne).ne hout.ne'
    _ = _ := measure_inter_add_sdiff _ hm

/-- **A Borel indicator with no representative continuous at even one point.** There exists a
Borel subset $E$ of the real line such that every real function equal to $\mathbf 1_E$
Lebesgue almost everywhere is discontinuous everywhere.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, §4B, the paragraph before 4.25,
p. 113 (https://measure.axler.net/). -/
theorem exists_borel_indicator_ae_nowhere_continuous :
    ∃ E : Set ℝ, MeasurableSet E ∧ ∀ g : ℝ → ℝ, g =ᵐ[volume] E.indicator 1 →
      ∀ x, ¬ ContinuousAt g x := by
  obtain ⟨K, hc, hsplit⟩ := exists_compact_seq_splitting_open
  let E := ⋃ n, K n
  refine ⟨E, MeasurableSet.iUnion (fun n ↦ (hc n).isClosed.measurableSet), ?_⟩
  intro g h x hcont
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hcont (1 / 3) (by norm_num)
  let U := Metric.ball x δ
  obtain ⟨hin, hout⟩ := hsplit U Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ⟩
  obtain ⟨y, hy, hey⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hin.ne' (ae_restrict_of_ae h)
  obtain ⟨z, hz, hez⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hout.ne' (ae_restrict_of_ae h)
  have hy' : g y = 1 := by simpa [E, hy.2] using hey
  have hz' : g z = 0 := by simpa [E, hz.2] using hez
  have hxy := hb (Metric.mem_ball.mp hy.1)
  have hxz := hb (Metric.mem_ball.mp hz.1)
  have htri := dist_triangle_right (g y) (g z) (g x)
  rw [hy', hz'] at htri
  rw [hy'] at hxy
  rw [hz'] at hxz
  norm_num at hxz htri
  linarith

end Real
