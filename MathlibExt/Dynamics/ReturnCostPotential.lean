/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One potential for all irreversible free steps

An edge from `x` to `y` costs `c x y`. A potential may increase by at most the cost of
an edge, so it cannot increase along a free step. It can drop strictly only if returning
costs a positive amount, uniformly over finite walks. On a separable pseudometric space
one bounded potential realizes all these possible strict drops simultaneously.
-/

public section

namespace MathlibExt.Dynamics

open Finset

variable {X : Type*}

private theorem walk_bound {c : X → X → ℝ} {f : X → ℝ}
    (hf : ∀ x y, f y ≤ f x + c x y) (n : ℕ) (v : ℕ → X) :
    f (v n) - f (v 0) ≤ ∑ i ∈ range n, c (v i) (v (i + 1)) := by
  rw [← sum_range_sub (fun i => f (v i)) n]
  exact sum_le_sum fun i _ => by linarith only [hf (v i) (v (i + 1))]

/-- For arbitrary nonnegative directed costs, one `[0,1]`-valued potential based at `a`
realizes the largest possible increase within this range to every endpoint at once.
Its value is at least `r ≤ 1` exactly when every finite walk from `a` to that endpoint
costs at least `r`. No triangle inequality or attainment of a shortest walk is required. -/
theorem exists_return_cost_potential (c : X → X → ℝ) (hc : ∀ x y, 0 ≤ c x y) (a : X) :
    ∃ f : X → ℝ, f a = 0 ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x y, f y ≤ f x + c x y) ∧
      ∀ x r, r ≤ 1 → (r ≤ f x ↔ ∀ (n : ℕ) (v : ℕ → X), v 0 = a → v n = x →
        r ≤ ∑ i ∈ range n, c (v i) (v (i + 1))) := by
  let S (x : X) := {s : ℝ | s = 1 ∨ ∃ (n : ℕ) (v : ℕ → X), v 0 = a ∧ v n = x ∧
    s = ∑ i ∈ range n, c (v i) (v (i + 1))}
  have ne (x : X) : (S x).Nonempty := ⟨1, Or.inl rfl⟩
  have nonneg (x : X) : 0 ∈ lowerBounds (S x) := by
    rintro _ (rfl | ⟨n, v, _, _, rfl⟩)
    · exact zero_le_one
    · exact sum_nonneg fun i _ => hc _ _
  let f (x : X) := sInf (S x)
  have bound (x : X) : 0 ≤ f x ∧ f x ≤ 1 :=
    ⟨le_csInf (ne x) (nonneg x), csInf_le ⟨_, nonneg x⟩ (Or.inl rfl)⟩
  have walk (n : ℕ) (v : ℕ → X) (h : v 0 = a) :
      f (v n) ≤ ∑ i ∈ range n, c (v i) (v (i + 1)) :=
    csInf_le ⟨_, nonneg _⟩ (Or.inr ⟨n, v, h, rfl, rfl⟩)
  refine ⟨f, le_antisymm (by simpa using walk 0 (fun _ => a) rfl) (bound a).1, bound, ?_, ?_⟩
  · intro x y
    refine sub_le_iff_le_add.mp (le_csInf (ne x) ?_)
    rintro _ (rfl | ⟨n, v, hv, rfl, rfl⟩)
    · linarith only [(bound y).2, hc x y]
    · let u := Function.update v (n + 1) y
      have hu (i : ℕ) (hi : i ≤ n) : u i = v i := Function.update_of_ne (by omega) _ _
      have h := walk (n + 1) u ((hu 0 (Nat.zero_le _)).trans hv)
      have he : u (n + 1) = y := Function.update_self _ _ _
      rw [sum_range_succ, he, hu n le_rfl] at h
      have hs : ∑ i ∈ range n, c (u i) (u (i + 1)) = ∑ i ∈ range n, c (v i) (v (i + 1)) := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [hu i (by omega), hu (i + 1) (by omega)]
      rw [hs] at h
      exact sub_le_iff_le_add.mpr h
  · intro x r hr
    constructor
    · rintro h n v hv rfl
      exact h.trans (walk n v hv)
    · intro h
      apply le_csInf (ne x)
      rintro _ (rfl | ⟨n, v, hv, hx, rfl⟩)
      · exact hr
      · exact h n v hv hx

/-- If directed costs are nonnegative and bounded by distance on a separable pseudometric
space, there is a single `[0,1]`-valued 1-Lipschitz potential whose increases are bounded
by the costs. On every free step `x → y` it decreases strictly if and only if the costs
of all finite walks from `y` back to `x` have a strictly positive common lower bound.
The cost function need not be continuous, and the free steps need not form a closed set. -/
theorem exists_strict_descent_iff_returns [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] (c : X → X → ℝ)
    (hc : ∀ x y, 0 ≤ c x y) (hd : ∀ x y, c x y ≤ dist x y) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x y, f y ≤ f x + c x y) ∧ ∀ x y, c x y = 0 →
        (f y < f x ↔ ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (v : ℕ → X), v 0 = y → v n = x →
          r ≤ ∑ i ∈ range n, c (v i) (v (i + 1))) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨fun _ => 0, LipschitzWith.of_le_add_mul 1 (fun x => isEmptyElim x),
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | inr h =>
    choose P base bounds step level using exists_return_cost_potential c hc
    let d := TopologicalSpace.denseSeq X
    let w (n : ℕ) := (1 / 2 : ℝ) ^ n * (1 / 2)
    have pos (n : ℕ) : 0 < w n := mul_pos (pow_pos (by norm_num) _) (by norm_num)
    have sw : Summable w := summable_geometric_two.mul_right _
    have total : ∑' n, w n = 1 := by
      unfold w
      rw [tsum_mul_right, tsum_geometric_two]
      norm_num
    let g (x : X) (n : ℕ) := w n * P (d n) x
    have gn (x : X) (n : ℕ) : 0 ≤ g x n := mul_nonneg (pos n).le (bounds _ x).1
    have gu (x : X) (n : ℕ) : g x n ≤ w n := mul_le_of_le_one_right (pos n).le (bounds _ x).2
    have sg (x : X) : Summable (g x) := Summable.of_nonneg_of_le (gn x) (gu x) sw
    let f (x : X) := ∑' n, g x n
    have inc (x y : X) : f y ≤ f x + c x y := by
      have hxy (n : ℕ) : g y n ≤ g x n + w n * c x y := by
        unfold g
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (step _ x y) (pos n).le
      have he := (sg y).tsum_le_tsum hxy ((sg x).add (sw.mul_right (c x y)))
      rw [(sg x).tsum_add (sw.mul_right _), sw.tsum_mul_right, total, one_mul] at he
      exact he
    refine ⟨f, LipschitzWith.of_le_add_mul 1 ?_, fun x => ⟨tsum_nonneg (gn x),
      ((sg x).tsum_le_tsum (gu x) sw).trans_eq total⟩, inc, ?_⟩
    · intro x y
      simpa [dist_comm y x] using (inc y x).trans (add_le_add_right (hd y x) (f y))
    · intro x y hxy
      constructor
      · intro hlt
        refine ⟨f x - f y, sub_pos.mpr hlt, ?_⟩
        rintro n v rfl rfl
        exact walk_bound inc n v
      · rintro ⟨r, hr, ret⟩
        let t := min 1 r
        have ht : 0 < t := lt_min zero_lt_one hr
        have lower : t ≤ P y x := (level y x t (min_le_left _ _)).2
          fun n v h₀ hn => (min_le_right _ _).trans (ret n v h₀ hn)
        obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq X)
          y (t / 2) (half_pos ht)
        change dist y (d n) < t / 2 at hn
        have near : P y (d n) ≤ dist y (d n) := by
          linarith only [step y y (d n), base y, hd y (d n)]
        have back : P (d n) y ≤ dist y (d n) := by
          linarith only [step (d n) (d n) y, base (d n), hd (d n) y, dist_comm y (d n)]
        have sep : P y x - P y (d n) ≤ P (d n) x := by
          apply (level (d n) x _ (by linarith only [(bounds y x).2, (bounds y (d n)).1])).2
          rintro m v hv hx
          simpa only [hv, hx] using walk_bound (step y) m v
        have weak (i : ℕ) : g y i ≤ g x i := by
          apply mul_le_mul_of_nonneg_left _ (pos i).le
          simpa only [hxy, add_zero] using step (d i) x y
        exact (sg y).tsum_lt_tsum weak (i := n)
          (mul_lt_mul_of_pos_left (by linarith only [back, near, lower, hn, sep]) (pos n)) (sg x)

end MathlibExt.Dynamics
