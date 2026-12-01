/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Packing lemma for quadtree cells

A collection of closed dyadic cells in the unit cube that have pairwise disjoint interiors,
side length at least `x > 0`, and meet an open Euclidean ball of radius `r > 0`, has at most
`(1 + ⌈2 * r / x⌉₊)^d ≤ (3 * max 2 (r / x))^d` cells in dimension `d`. The proof chooses the
smallest dyadic grid side at least `x` for a nonempty collection. The half-open ranges of integer
indices count closed grid cells; touching the sphere without meeting the open ball does not qualify.

## References

* David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 16, "Packing Lemma", p. 102 and Figure 91.
  https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf
-/

namespace Cslib.Algorithms.Lean.Geometry

open Set

/- Count the grid intervals meeting an open coordinate interval. -/
private theorem card_grid_le (l u : ℝ) :
    (Finset.Ico ⌊l⌋ ⌈u⌉).card ≤ 1 + ⌈u - l⌉₊ := by
  have hceil : ⌈u⌉ ≤ ⌊l⌋ + (1 + (⌈u - l⌉₊ : ℤ)) := by
    apply Int.ceil_le.mpr
    push_cast
    linarith [Int.lt_floor_add_one l, Nat.le_ceil (u - l)]
  rw [Int.card_Ico, Int.toNat_le]
  push_cast
  linarith

/- Select a fine grid interval inside a coarse interval with integral endpoints. -/
private theorem exists_grid_index {a b : ℤ} {l u y : ℝ} (hab : a < b)
    (hay : (a : ℝ) ≤ y) (hyb : y ≤ (b : ℝ)) (hly : l < y) (hyu : y < u) :
    ∃ q ∈ Finset.Ico ⌊l⌋ ⌈u⌉, a ≤ q ∧ q < b := by
  refine ⟨max a ⌊l⌋, Finset.mem_Ico.mpr ⟨le_max_right .., ?_⟩,
    le_max_left .., max_lt hab (Int.floor_lt.mpr (hly.trans_le hyb))⟩
  exact max_lt (Int.lt_ceil.mpr (hay.trans_lt hyu)) (Int.floor_lt_ceil_of_lt (hly.trans hyu))

/-- **Packing lemma for quadtree cells.** Let `X` be a set of closed dyadic cells in `[0, 1]^d`
with pairwise disjoint interiors. Each cell has depth `j : ℕ` and coordinate indices
`0 ≤ kᵢ < 2^j`: its coordinate intervals are `[kᵢ / 2^j, (kᵢ + 1) / 2^j]`.
Suppose its side length `1 / 2^j` is at least `x > 0` and every cell meets the open Euclidean
ball of center `c` and radius `r > 0`. The extended cardinality of `X` is at most
`(1 + ⌈2 * r / x⌉₊)^d`; this bound is at most `(3 * max 2 (r / x))^d` over `ℝ`, giving the
fixed-dimension big-O bound with constant `3^d`. No finiteness assumption is needed. The empty
collection is allowed, and the bound also holds for `d = 0`, with an empty coordinate product.
Disjointness is required of the interiors only, so shared cell boundaries are allowed.

Source: David M. Mount, *CMSC 754: Computational Geometry* (Spring 2020), Lecture 16,
"Packing Lemma", p. 102 and Figure 91. -/
public theorem encard_quadtreeCells_meeting_ball_le {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (X : Set (Set (EuclideanSpace ℝ (Fin d))))
    (hdisj : X.PairwiseDisjoint interior)
    (hcell : ∀ A ∈ X, ∃ (j : ℕ) (k : Fin d → Fin (2 ^ j)),
      x ≤ ((2 : ℝ) ^ j)⁻¹ ∧ A = WithLp.ofLp ⁻¹' Set.pi Set.univ (fun i =>
        Icc ((k i).val / (2 : ℝ) ^ j) (((k i).val + 1) / (2 : ℝ) ^ j)))
    (hmeets : ∀ A ∈ X, (A ∩ Metric.ball c r).Nonempty) :
    X.encard ≤ ((1 + ⌈2 * r / x⌉₊) ^ d : ℕ) ∧
      ((1 + ⌈2 * r / x⌉₊ : ℕ) : ℝ) ^ d ≤ (3 * max 2 (r / x)) ^ d := by
  refine ⟨?_, ?_⟩
  · obtain rfl | ⟨A₀, hA₀⟩ := X.eq_empty_or_nonempty
    · simp
    obtain ⟨j₀, _, hj₀, _⟩ := hcell A₀ hA₀
    have depth_bound {j : ℕ} (hj : x ≤ ((2 : ℝ) ^ j)⁻¹) : (2 : ℝ) ^ j ≤ x⁻¹ :=
      (le_inv_comm₀ (by positivity) hx).2 hj
    have hscale : (1 : ℝ) ≤ x⁻¹ := (one_le_pow₀ (by norm_num) (n := j₀)).trans (depth_bound hj₀)
    obtain ⟨J, hJ, hJnext⟩ := exists_nat_pow_near hscale (show (1 : ℝ) < 2 by norm_num)
    let D : ℝ := 2 ^ J
    have hD : 0 < D := by dsimp [D]; positivity
    let l (i : Fin d) := (c i - r) * D
    let u (i : Fin d) := (c i + r) * D
    let grid (i : Fin d) := Finset.Ico ⌊l i⌋ ⌈u i⌉
    -- Give each cell a grid index meeting the open bounding box of the ball. The corresponding
    -- fine cube's midpoint belongs to the interior of the original cell.
    let mid (q : ∀ i, ↥(grid i)) : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i => (((q i).val : ℝ) + 1 / 2) / D)
    have select (A : X) : ∃ q, mid q ∈ interior A.val := by
      obtain ⟨j, k, hj, hA⟩ := hcell A.val A.property
      have hjJ : j ≤ J := by
        by_contra! h
        exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h).trans
          (depth_bound hj))) hJnext
      let m : ℕ := 2 ^ (J - j)
      have hm : 0 < m := by dsimp [m]; positivity
      have hmul : D = (2 : ℝ) ^ j * (m : ℝ) := by
        simp only [D, m, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_of_le hjJ]
      let a (i : Fin d) : ℤ := (k i).val * (m : ℤ)
      let b (i : Fin d) : ℤ := ((k i).val + 1) * (m : ℤ)
      have ha (i) : (a i : ℝ) = ((k i).val / (2 : ℝ) ^ j) * D := by
        rw [hmul]
        push_cast [a]
        field_simp
      have hb (i) : (b i : ℝ) = (((k i).val + 1) / (2 : ℝ) ^ j) * D := by
        rw [hmul]
        push_cast [b]
        field_simp
      obtain ⟨p, hpA, hpB⟩ := hmeets A.val A.property
      rw [hA] at hpA
      simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_Icc] at hpA
      have hq (i) : ∃ q : ↥(grid i), a i ≤ q.val ∧ q.val < b i := by
        have hp := (PiLp.dist_apply_le p c i).trans_lt (Metric.mem_ball.mp hpB)
        rw [Real.dist_eq, abs_lt] at hp
        have hly : l i < p i * D := mul_lt_mul_of_pos_right (by linarith [hp.1]) hD
        have hyu : p i * D < u i := mul_lt_mul_of_pos_right (by linarith [hp.2]) hD
        have hab : a i < b i := by
          exact mul_lt_mul_of_pos_right (by simp) (by exact_mod_cast hm)
        obtain ⟨q, hq, haq, hqb⟩ := exists_grid_index hab
          (by rw [ha]; exact mul_le_mul_of_nonneg_right (hpA i).1 hD.le)
          (by rw [hb]; exact mul_le_mul_of_nonneg_right (hpA i).2 hD.le) hly hyu
        exact ⟨⟨q, hq⟩, haq, hqb⟩
      choose q hq using hq
      use q
      rw [hA]
      let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
      change mid q ∈ interior (e ⁻¹' Set.pi Set.univ (fun i => Icc _ _))
      rw [← e.preimage_interior, interior_pi_set finite_univ]
      simp only [interior_Icc, mem_preimage, mem_pi, mem_univ, true_implies, mem_Ioo]
      intro i
      change ((k i).val / (2 : ℝ) ^ j < (((q i).val : ℝ) + 1 / 2) / D) ∧
        ((((q i).val : ℝ) + 1 / 2) / D < ((k i).val + 1) / (2 : ℝ) ^ j)
      rw [lt_div_iff₀ hD, div_lt_iff₀ hD, ← ha, ← hb]
      have hlo : (a i : ℝ) ≤ ((q i).val : ℝ) := by exact_mod_cast (hq i).1
      have hhi : ((q i).val : ℝ) + 1 ≤ (b i : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr (hq i).2
      constructor <;> linarith
    choose f hf using select
    have hinj : Function.Injective f := by
      intro A B h
      by_contra hne
      have hAB : A.val ≠ B.val := fun he => hne (Subtype.ext he)
      exact Set.disjoint_left.mp (hdisj A.property B.property hAB) (hf A) (h ▸ hf B)
    have hcard (i : Fin d) : (grid i).card ≤ 1 + ⌈2 * r / x⌉₊ := by
      have hwidth : u i - l i ≤ 2 * r / x := by
        calc
          u i - l i = 2 * r * D := by simp only [u, l]; ring
          _ ≤ 2 * r * x⁻¹ := mul_le_mul_of_nonneg_left hJ (by positivity)
          _ = 2 * r / x := (div_eq_mul_inv ..).symm
      exact (card_grid_le (l i) (u i)).trans (Nat.add_le_add_left (Nat.ceil_mono hwidth) 1)
    calc
      X.encard ≤ ENat.card (∀ i, ↥(grid i)) := ENat.card_le_card_of_injective hinj
      _ = (∏ i, (grid i).card : ℕ) := by
        rw [ENat.card_eq_coe_fintype_card, Fintype.card_pi]
        simp only [Fintype.card_coe]
      _ ≤ ((1 + ⌈2 * r / x⌉₊) ^ d : ℕ) := by
        exact_mod_cast (calc
          ∏ i, (grid i).card ≤ ∏ _ : Fin d, (1 + ⌈2 * r / x⌉₊) :=
            Finset.prod_le_prod (fun i _ => hcard i)
          _ = (1 + ⌈2 * r / x⌉₊) ^ d := by simp)
  · rw [mul_div_assoc]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * (r / x) by positivity)
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith [le_max_left (2 : ℝ) (r / x), le_max_right (2 : ℝ) (r / x)]

end Cslib.Algorithms.Lean.Geometry
