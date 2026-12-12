/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/NumberTheory/DuffinSchaeffer.lean` (leanprover/lean-eval), problem `duffin_schaeffer`
at commit 38361be884302c7edce1908c4aef8296eb2cb27e.
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

The statement in `duffin_schaeffer_of_dsCore` is adapted from this source. The proof is new.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.ApproxSet
public import Mathlib.NumberTheory.WellApproximable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The Duffin–Schaeffer conjecture on the unit circle

Mathlib's `addWellApproximable UnitAddCircle δ` is the set of points of $\mathbb{R}/\mathbb{Z}$
lying within $\delta_n$ of a point of exact additive order $n$ for infinitely many $n \ge 1$; the
points of order $n$ are the reduced fractions $a/n$ modulo $1$. This file derives the
Duffin–Schaeffer conjecture in this form from `DSCore`, Theorem 1 of D. Koukoulopoulos and
J. Maynard (*On the Duffin–Schaeffer conjecture*, Ann. of Math. 192 (2020), 251–307) for
$\psi : \mathbb{N} \to \mathbb{R}$.

The convergent half is the Borel–Cantelli lemma: the $\varphi(n)$ open balls of radius $\delta_n$
have total measure at most $2\varphi(n)\delta_n$. For the divergent half, `DSCore` is applied to
$\psi(q) = q\delta_q/2$, whose closed balls of radius $\delta_q/2$ around $a/q$ lie in the open
balls of radius $\delta_q$ at every irrational point, and the result is carried to the circle by the
measure-preserving quotient map on $(0, 1]$.

## Main results

* `duffin_schaeffer_of_dsCore`: `DSCore` implies that, for $\delta \ge 0$, the set
  `addWellApproximable UnitAddCircle δ` has measure $1$ if and only if
  $\sum_n \varphi(n)\delta_n$ diverges.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open MeasureTheory Metric Set Filter

private theorem volume_approxAddOrderOf_le {n : ℕ} (hn : 0 < n) (r : ℝ) :
    volume (approxAddOrderOf UnitAddCircle n r) ≤ ENNReal.ofReal (2 * (n.totient * r)) := by
  classical
  have hS := AddCircle.finite_setOfPred_addOrderOf_eq (1 : ℝ) hn
  have hcard : hS.toFinset.card = n.totient := by
    rw [← Nat.card_eq_card_finite_toFinset hS]
    exact AddCircle.card_addOrderOf_eq_totient (1 : ℝ)
  rcases le_or_gt r 0 with hr | hr
  · simp [approxAddOrderOf, thickening_of_nonpos hr]
  calc volume (approxAddOrderOf UnitAddCircle n r)
      = volume (⋃ y ∈ hS.toFinset, ball y r) := by
        rw [approxAddOrderOf, thickening_eq_biUnion_ball]
        simp
    _ ≤ ∑ y ∈ hS.toFinset, volume (ball y r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ hS.toFinset, ENNReal.ofReal (2 * r) := by
        gcongr with y
        calc volume (ball y r) ≤ volume (closedBall y r) := measure_mono ball_subset_closedBall
          _ = ENNReal.ofReal (min 1 (2 * r)) := AddCircle.volume_closedBall 1 r
          _ ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = ENNReal.ofReal (2 * (n.totient * r)) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

private theorem volume_addWellApproximable_of_summable {δ : ℕ → ℝ} (hδ : ∀ n, 0 ≤ δ n)
    (hs : Summable fun n : ℕ ↦ n.totient * δ n) :
    volume (addWellApproximable UnitAddCircle δ) = 0 := by
  classical
  let s : ℕ → Set UnitAddCircle := fun n ↦
    if 0 < n then approxAddOrderOf UnitAddCircle n (δ n) else ∅
  have hsub : addWellApproximable UnitAddCircle δ ⊆ limsup s atTop := by
    intro x hx
    rw [addWellApproximable, ← Nat.cofinite_eq_atTop, cofinite.blimsup_set_eq] at hx
    rw [← Nat.cofinite_eq_atTop, cofinite.limsup_set_eq]
    refine hx.mono fun n hn ↦ ?_
    simpa [s, hn.1] using hn.2
  refine measure_mono_null hsub (measure_limsup_atTop_eq_zero ?_)
  have hle : ∀ n, volume (s n) ≤ ENNReal.ofReal (2 * (n.totient * δ n)) := by
    intro n
    by_cases hn : 0 < n
    · simpa [s, hn] using volume_approxAddOrderOf_le hn (δ n)
    · simp [s, hn]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by have := hδ n; positivity) (hs.mul_left 2)]
  exact ENNReal.ofReal_ne_top

private theorem dist_mk_le (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

-- At an irrational point the closed ball of radius `δ q / 2` lies in the open ball of radius
-- `δ q`, so the limsup set of `ψ q = q δ q / 2` maps into the well-approximable set.
private theorem limsupSet_diff_subset (δ : ℕ → ℝ) :
    limsupSet (fun q ↦ q * δ q / 2) \ range ((↑) : ℚ → ℝ) ⊆
      (QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' addWellApproximable UnitAddCircle δ := by
  intro x ⟨hx, hxq⟩
  rw [mem_preimage, addWellApproximable, ← Nat.cofinite_eq_atTop, cofinite.blimsup_set_eq]
  refine Infinite.mono (fun q hq ↦ ?_) hx
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, approxSet_zero] at hq
  simp only [approxSet, mem_ofPred_eq, mem_inter_iff, mem_iUnion, Finset.mem_filter,
    Finset.mem_range, exists_prop] at hq
  obtain ⟨-, a, ⟨-, hcop⟩, hball⟩ := hq
  refine ⟨hq0, mem_thickening_iff.mpr ⟨((a / q * 1 : ℝ) : UnitAddCircle),
    AddCircle.addOrderOf_div_of_gcd_eq_one hq0 hcop, ?_⟩⟩
  rw [mem_closedBall] at hball
  have hne : x ≠ a / q := by
    rintro rfl
    exact hxq ⟨a / q, by push_cast; rfl⟩
  have hpos : 0 < dist x (a / q) := dist_pos.mpr hne
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hrad : (q : ℝ) * δ q / 2 / q = δ q / 2 := by field_simp
  rw [hrad] at hball
  rw [mul_one]
  exact (dist_mk_le _ _).trans_lt (by linarith)

/-- **The Duffin–Schaeffer conjecture on the unit circle, from `DSCore`.** Assume `DSCore`: for
every $\psi : \mathbb{N} \to [0, \infty)$ such that $\sum_q \psi(q)\varphi(q)/q$ diverges,
almost every $\alpha \in [0, 1]$ lies within $\psi(q)/q$ of a reduced fraction $a/q$ with
$0 \le a \le q$ for infinitely many $q$. Let $(\delta_n)_{n \in \mathbb{N}}$ be nonnegative reals
and let $W$ be the set of points $x$ of $\mathbb{R}/\mathbb{Z}$ such that, for infinitely many
positive integers $n$, the distance from $x$ to some point of additive order exactly $n$ is less
than $\delta_n$. Then $W$ has measure $1$ for the Haar measure of total mass $1$ if and only if
$\sum_n \varphi(n)\delta_n$ diverges, where $\varphi$ is Euler's totient function.

Source: D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Ann. of Math. 192
(2020), 251–307, Theorem 1; the convergent half is the Borel–Cantelli lemma. -/
theorem duffin_schaeffer_of_dsCore (h : DSCore) (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) :
    volume (addWellApproximable UnitAddCircle δ) = 1 ↔
      ¬ Summable fun n : ℕ => n.totient * δ n := by
  constructor
  · intro h1 hs
    rw [volume_addWellApproximable_of_summable hδ hs] at h1
    exact zero_ne_one h1
  · intro hdiv
    set ψ : ℕ → ℝ := fun q ↦ q * δ q / 2
    have hψ : ∀ q, 0 ≤ ψ q := fun q ↦ by have := hδ q; positivity
    have heq : (fun q ↦ ψ q * Nat.totient q / q) =
        fun q : ℕ ↦ (1 / 2 : ℝ) * (q.totient * δ q) := by
      funext q
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp [ψ]
      · have : (0 : ℝ) < q := by exact_mod_cast hq
        simp only [ψ]
        field_simp
    have hdiv' : ¬ Summable fun q ↦ ψ q * Nat.totient q / q := by
      rw [heq, summable_mul_left_iff (by norm_num)]
      exact hdiv
    have h1 := h ψ hψ hdiv'
    set S := limsupSet ψ \ range ((↑) : ℚ → ℝ)
    have hS : volume S = 1 := by
      rw [measure_sdiff_null ((Set.countable_range _).measure_zero _), h1]
    have hSI : S ∩ Ioc 0 (0 + 1) = S := by
      refine inter_eq_left.mpr fun x hx ↦ ?_
      have hx01 : x ∈ Icc (0 : ℝ) 1 := limsupSet_subset_Icc ψ hx.1
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hx.2 ⟨0, by simp⟩
      exact ⟨lt_of_le_of_ne hx01.1 (Ne.symm hx0), by simpa using hx01.2⟩
    have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
    apply le_antisymm
    · calc volume (addWellApproximable UnitAddCircle δ) ≤ volume (univ : Set UnitAddCircle) :=
            measure_mono (subset_univ _)
        _ = 1 := by simp [AddCircle.measure_univ]
    · calc (1 : ENNReal) = volume S := hS.symm
        _ = volume.restrict (Ioc 0 (0 + 1)) S := by
            rw [Measure.restrict_apply' measurableSet_Ioc, hSI]
        _ ≤ volume.restrict (Ioc 0 (0 + 1))
              (QuotientAddGroup.mk ⁻¹' addWellApproximable UnitAddCircle δ) :=
            measure_mono (limsupSet_diff_subset δ)
        _ ≤ Measure.map QuotientAddGroup.mk (volume.restrict (Ioc (0 : ℝ) (0 + 1)))
              (addWellApproximable UnitAddCircle δ) :=
            Measure.le_map_apply hmp.measurable.aemeasurable _
        _ = volume (addWellApproximable UnitAddCircle δ) := by rw [hmp.map_eq]

end MathlibExt.NumberTheory.DuffinSchaeffer
