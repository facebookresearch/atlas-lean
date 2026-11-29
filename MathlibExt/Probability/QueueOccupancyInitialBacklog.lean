/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Probability.QueueOccupancyArea

/-!
# Area under the number-in-system path with an initial backlog

For finitely many real arrival and departure pairs with arrival no later than departure, the area
under the number-in-system path on $[0,T]$, $T \ge 0$, is the sum of the lengths of the stays
clipped to this window. A stay includes its arrival and excludes its departure.

## References

* Karl Sigman, *Notes on Little's Law ($l = \lambda w$)*, Columbia University lecture notes
  (2009), §1.1, eq. (1) and eqs. (7)–(12), pp. 1–2.
  <https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-LL.pdf>
  The finite indexing and allowance for arrivals before zero here extend the notes' area identity.
* `MathlibExt.Probability.QueueOccupancyArea`, `integral_queueOccupancy_eq_and_bounds`,
  supplies the nonnegative-arrival area identity used to integrate an individual stay.
-/

open Filter MeasureTheory Set

namespace MetaMathlibExt

-- Embed a single stay in the nonnegative sample path by placing later arrivals after the window.
private theorem integral_single_stay {x y T : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T) (hxy : x ≤ y) :
    (∫ s in (0 : ℝ)..T, (Ico x y).indicator (fun _ => (1 : ℝ)) s) = min (y - x) (T - x) := by
  let start (i : ℕ) := if i = 0 then x else T + (i : ℝ)
  have hzero : start 0 = x := ite_eq_left rfl
  have hnonneg (i : ℕ) : (i : ℝ) ≤ start i := by
    by_cases hi : i = 0
    · subst i
      simpa only [hzero, Nat.cast_zero] using hx
    · simp only [start, ite_eq_right hi]
      exact le_add_of_nonneg_left (hx.trans hxT)
  have hlate {i : ℕ} (hi : i ≠ 0) : T < start i := by
    have hpos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
    simpa only [start, ite_eq_right hi] using lt_add_of_pos_right T hpos
  have hmono : Monotone start := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        exact le_rfl
      · exact hzero ▸ hxT.trans (hlate hj).le
    · have hj : j ≠ 0 := fun h => hi (Nat.eq_zero_of_le_zero (h ▸ hij))
      simpa only [start, ite_eq_right hi, ite_eq_right hj] using
        add_le_add_right (Nat.cast_le.mpr hij) T
  have harr : {i | start i ≤ T} = ({0} : Set ℕ) := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [hzero, hxT]
    · simp [hi, (hlate hi).not_ge]
  have harea := (integral_queueOccupancy_eq_and_bounds (a := start) (w := fun _ => y - x)
    (fun i => (Nat.cast_nonneg i).trans (hnonneg i)) hmono
    (tendsto_atTop_mono hnonneg tendsto_natCast_atTop_atTop)
    (fun _ => sub_nonneg.mpr hxy) (hx.trans hxT)).1
  simp only [harr, Set.ncard_singleton, Finset.sum_range_one, hzero] at harea
  refine (intervalIntegral.integral_congr ?_).trans harea
  intro s hs
  rw [uIcc_of_le (hx.trans hxT)] at hs
  have hset : {i | start i ≤ s ∧ s < start i + (y - x)} =
      {i ∈ ({0} : Set ℕ) | s ∈ Ico x y} := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [hzero, mem_Ico]
    · simp [hi, (hs.2.trans_lt (hlate hi)).not_ge]
  by_cases hs' : s ∈ Ico x y <;> simp [hset, hs']

public section

/-- **Area under the number-in-system path with an initial backlog.** For a finite type of
customers with real arrival times $a_i$ and departure times $d_i \ge a_i$, let
$N(s) = \#\{i : a_i \le s < d_i\}$. For every $T \ge 0$ the integral of $N$ on $[0,T]$ is
$\sum_i \max(0,\min(d_i,T)-\max(a_i,0))$. This counts the time within the window of each stay,
including those that began before zero. A stay disjoint from the window or of zero length
contributes zero, as do all stays when $T=0$; an empty customer type gives an empty sum.
If every $a_i \ge 0$, the same sum is $\sum_{i:\,a_i \le T} \min(d_i-a_i,T-a_i)$.
There is no ordering assumption on the arrivals or departures, and no limit is asserted.

Source: Karl Sigman, *Notes on Little's Law ($l = \lambda w$)* (2009), §1.1, eq. (1) and
those notes' eqs. (7)–(12), pp. 1–2, for the occupancy convention and the nonnegative-arrival
formula; finite indexing and arrivals before zero are the extension here. -/
theorem integral_queueOccupancy_with_initial_backlog {ι : Type*} [Fintype ι] (a d : ι → ℝ)
    (had : ∀ i, a i ≤ d i) {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, ({i | a i ≤ s ∧ s < d i}.ncard : ℝ)) =
      (∑ i, max 0 (min (d i) T - max (a i) 0)) ∧
    ((∀ i, 0 ≤ a i) → (∑ i, max 0 (min (d i) T - max (a i) 0)) =
      ∑ i with a i ≤ T, min (d i - a i) (T - a i)) := by
  let visit (i : ι) := (Ico (a i) (d i)).indicator (fun _ => (1 : ℝ))
  have hcount (s : ℝ) : ({i | a i ≤ s ∧ s < d i}.ncard : ℝ) = ∑ i, visit i s := by
    have hset : {i | a i ≤ s ∧ s < d i} =
        ((Finset.univ.filter fun i => a i ≤ s ∧ s < d i) : Set ι) := by
      ext i
      simp
    rw [hset, Set.ncard_coe_finset, ← Finset.sum_boole]
    exact Finset.sum_congr rfl fun i _ => by simp [visit, Set.indicator, mem_Ico]
  have hint (i : ι) : IntervalIntegrable (visit i) volume 0 T := by
    apply Integrable.intervalIntegrable
    exact (integrable_indicator_iff measurableSet_Ico).2
      (integrableOn_const (by simp [Real.volume_Ico]))
  have hstay (i : ι) : (∫ s in (0 : ℝ)..T, visit i s) = max 0 (min (d i) T - max (a i) 0) := by
    let x := max (a i) 0
    change _ = max 0 (min (d i) T - x)
    by_cases hx : x ≤ T
    · let y := max (d i) x
      calc
        _ = ∫ s in (0 : ℝ)..T, (Ico x y).indicator (fun _ => (1 : ℝ)) s := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le hT] at hs
          have hmem : s ∈ Ico (a i) (d i) ↔ s ∈ Ico x y := by
            constructor
            · exact fun h => ⟨max_le h.1 hs.1, h.2.trans_le (le_max_left _ _)⟩
            · intro h
              exact ⟨(le_max_left _ _).trans h.1, (lt_max_iff.mp h.2).resolve_right h.1.not_gt⟩
          simp [visit, Set.indicator, hmem]
        _ = min (y - x) (T - x) := integral_single_stay (le_max_right _ _) hx (le_max_right _ _)
        _ = _ := by
          by_cases hd : d i ≤ x
          · simp [y, max_eq_right hd, min_eq_left (sub_nonneg.mpr hx),
              max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans hd))]
          · have hdx := le_of_not_ge hd
            rw [show y = d i from max_eq_left hdx, min_sub_sub_right,
              max_eq_right (sub_nonneg.mpr (le_min hdx hx))]
    · rw [max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (le_of_not_ge hx)))]
      calc
        _ = ∫ s in (0 : ℝ)..T, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le hT] at hs
          have hnot : s ∉ Ico (a i) (d i) := fun h => hx ((max_le h.1 hs.1).trans hs.2)
          exact Set.indicator_of_notMem hnot _
        _ = 0 := intervalIntegral.integral_zero
  refine ⟨?_, ?_⟩
  · simp only [hcount, intervalIntegral.integral_finsetSum (fun i _ => hint i), hstay]
  · intro ha
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [max_eq_left (ha i)]
    by_cases hi : a i ≤ T
    · rw [ite_eq_left hi, max_eq_right (sub_nonneg.mpr (le_min (had i) hi)), min_sub_sub_right]
    · rw [ite_eq_right hi]
      exact max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (le_of_not_ge hi)))

end

end MetaMathlibExt
