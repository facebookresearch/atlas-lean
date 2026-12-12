/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.TreeTripod
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree frequencies of bounded labeled trees

For a tree on `N ≥ 2` labels and a cap `D ≥ 2`, coordinate `i : Fin D` represents degree
`i.val + 1`. The empirical vector has mean
`2 - 2/N`, not two. Moving two vertices' worth of mass from degree one to two, or one
vertex's worth from degree one to three when available, gives explicit mean-two vectors.
These are changes of a frequency vector, not modifications of the underlying tree. At `N = 1`
the sole vertex has degree zero: its positive-degree histogram has total mass zero, so these
normalization and projection statements do not apply.
-/

@[expose] public section
noncomputable section
open Finset SimpleGraph

namespace MathlibExt.Probability.BoundedTreeDegree

open Classical in
/-- All simple undirected trees on the fixed label set `Fin N` with maximum degree at most `D`.
No quotient by relabeling and no choice of root or child order is taken. The probability model
uses `N,D ≥ 2`. -/
abbrev Tree (N D : ℕ) :=
  {G : SimpleGraph (Fin N) // G.IsTree ∧ ∀ v, G.degree v ≤ D}

variable {N D : ℕ}

private lemma path_neighbor_card_le_two (v : Fin N) :
    Nat.card ((pathGraph N).neighborSet v) ≤ 2 := by
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  let e : Fin N ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hsub : ((pathGraph N).neighborFinset v).map e ⊆ {v.val - 1, v.val + 1} := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hx
    change w.val ∈ ({v.val - 1, v.val + 1} : Finset ℕ)
    simp only [mem_insert, mem_singleton]
    rw [mem_neighborFinset, pathGraph_adj] at hw
    rcases hw with h | h
    · right; omega
    · left; omega
  have hcard := card_le_card hsub
  rw [card_map, card_neighborFinset_eq_degree] at hcard
  exact hcard.trans ((card_insert_le _ _).trans (by simp))

/-- The path on the labels witnesses nonemptiness at every size and cap at least two. -/
theorem tree_nonempty (hN : 2 ≤ N) (hD : 2 ≤ D) : Nonempty (Tree N D) := by
  cases N with
  | zero => omega
  | succ n =>
    refine ⟨⟨pathGraph (n + 1), isTree_pathGraph_add_one n, fun v => ?_⟩⟩
    -- Take the enumeration from the degree bound, not from instance search on the path.
    have bound (f : Fintype ((pathGraph (n + 1)).neighborSet v)) : @Fintype.card _ f ≤ D :=
      (@Nat.card_eq_fintype_card _ f).symm.le.trans ((path_neighbor_card_le_two v).trans hD)
    rw [← card_neighborSet_eq_degree]
    exact bound _

open Classical in
/-- Number of vertices in degree class `i.val + 1`. -/
def degreeCount (T : Tree N D) (i : Fin D) : ℕ :=
  (univ.filter fun v => T.val.degree v = i.val + 1).card

/-- Fraction of all labels in each positive degree class. These fractions sum to one for
`N ≥ 2`; for a singleton the degree-zero vertex belongs to none of the bins. -/
def frequency (T : Tree N D) (i : Fin D) : ℝ := (degreeCount T i : ℝ) / N

open Classical in
private lemma count_moment (T : Tree N D) (hN : 2 ≤ N) (w : ℕ → ℝ) :
    ∑ i : Fin D, w (i.val + 1) * degreeCount T i = ∑ v, w (T.val.degree v) := by
  have : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]; omega)
  have hpos (v : Fin N) : 0 < T.val.degree v :=
    lt_of_lt_of_le (T.property.1.connected.preconnected.minDegree_pos_of_nontrivial (G := T.val))
      (T.val.minDegree_le_degree v)
  let bin (v : Fin N) : Fin D := ⟨T.val.degree v - 1, by
    have := hpos v; have := T.property.2 v; omega⟩
  have hbin (v : Fin N) : (bin v).val + 1 = T.val.degree v := by
    change T.val.degree v - 1 + 1 = _
    have := hpos v; omega
  have hf (i : Fin D) : (univ.filter fun v => T.val.degree v = i.val + 1) =
      (univ.filter fun v => bin v = i) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, ← hbin v, Nat.add_right_cancel_iff, Fin.ext_iff]
  calc
    _ = ∑ i : Fin D, ∑ v ∈ univ.filter (fun v => bin v = i), w (T.val.degree v) := by
      apply sum_congr rfl; intro i _
      rw [degreeCount, hf]
      calc
        _ = ∑ _v ∈ univ.filter (fun v => bin v = i), w (i.val + 1) := by
          simp [nsmul_eq_mul, mul_comm]
        _ = _ := by
          apply sum_congr rfl; intro v hv
          rw [← hbin v, (mem_filter.mp hv).2]
    _ = _ := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

lemma frequency_nonneg (T : Tree N D) (i : Fin D) : 0 ≤ frequency T i := by
  unfold frequency; positivity

/-- For `N ≥ 2` the empirical degree frequencies sum to one. -/
theorem sum_frequency (T : Tree N D) (hN : 2 ≤ N) : ∑ i, frequency T i = 1 := by
  have h : (∑ i, (degreeCount T i : ℝ)) = N := by
    simpa using count_moment T hN (fun _ => 1)
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [frequency, ← Finset.sum_div, h]
  exact div_self hn

/-- For `N ≥ 2` the handshaking identity leaves a deficit of exactly `2/N` in the empirical
mean. -/
theorem mean_frequency (T : Tree N D) (hN : 2 ≤ N) :
    ∑ i, ((i.val : ℝ) + 1) * frequency T i = 2 - 2 / (N : ℝ) := by
  classical
  have he : T.val.edgeFinset.card + 1 = N := by simpa using T.property.1.card_edgeFinset
  have hs : (∑ v, T.val.degree v) + 2 = 2 * N := by
    rw [T.val.sum_degrees_eq_twice_card_edges]; omega
  have hr : (∑ v, (T.val.degree v : ℝ)) + 2 = 2 * (N : ℝ) := by exact_mod_cast hs
  have hw := count_moment T hN (fun k => (k : ℝ))
  push_cast at hw
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [frequency, ← mul_div_assoc, ← Finset.sum_div, hw]
  field_simp [hn]; linarith only [hr]

/-- Nonnegative probability vectors on degrees `1,…,D` with mean exactly two.
The unit upper bound on each coordinate follows from nonnegativity and total mass one. -/
def meanTwo (D : ℕ) : Set (Fin D → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, ((i.val : ℝ) + 1) * p i = 2}

/-- Unhalved ℓ¹ distance of two degree profiles. -/
def l1 (x y : Fin D → ℝ) : ℝ := ∑ i, |x i - y i|

/-- Transfer mass `t` out of the leaf coordinate and into degree `b.val + 1`. -/
def moveFromLeaf (hD : 2 ≤ D) (x : Fin D → ℝ) (b : Fin D) (t : ℝ) (i : Fin D) : ℝ :=
  x i - (if i = (⟨0, by omega⟩ : Fin D) then t else 0) + (if i = b then t else 0)

private lemma leaf_mass (T : Tree N D) (hN : 2 ≤ N) (hD : 2 ≤ D) :
    2 / (N : ℝ) ≤ frequency T ⟨0, by omega⟩ := by
  classical
  obtain ⟨a, b, hab, ha, hb⟩ := StatMech.Percolation.ftt_tree_two_leaves T.val
    T.property.1 (by simpa using hN)
  have hsub : ({a, b} : Finset (Fin N)) ⊆ univ.filter (fun v => T.val.degree v = 1) := by
    intro v hv
    rcases mem_insert.mp hv with h | h
    · simpa [h] using ha
    · simpa [mem_singleton.mp h] using hb
  have hcard : 2 ≤ degreeCount T ⟨0, by omega⟩ := by
    simpa [degreeCount, hab] using card_le_card hsub
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

private lemma move_spec (T : Tree N D) (hN : 2 ≤ N) (hD : 2 ≤ D) (b : Fin D)
    (hb : 0 < b.val) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 2 / (N : ℝ))
    (hfix : (b.val : ℝ) * t = 2 / (N : ℝ)) :
    moveFromLeaf hD (frequency T) b t ∈ meanTwo D ∧
      l1 (frequency T) (moveFromLeaf hD (frequency T) b t) = 2 * t := by
  let a : Fin D := ⟨0, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; change 0 = b.val at this; omega
  let x := frequency T
  let y := moveFromLeaf hD x b t
  have hy (i) : y i = x i - (if i = a then t else 0) + (if i = b then t else 0) := rfl
  change y ∈ meanTwo D ∧ l1 x y = _
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hy]
    by_cases hi : i = a
    · subst i
      simpa [hab] using sub_nonneg.mpr (ht'.trans (leaf_mass T hN hD))
    · rw [ite_eq_right hi, sub_zero]
      split
      · exact add_nonneg (frequency_nonneg T i) ht
      · simpa using frequency_nonneg T i
  · simp [hy, sum_add_distrib, sum_sub_distrib, x, sum_frequency T hN]
  · have hx := mean_frequency T hN
    change (∑ i, ((i.val : ℝ) + 1) * x i) = _ at hx
    simp only [hy, mul_add, mul_sub, mul_ite, mul_zero, sum_add_distrib, sum_sub_distrib]
    simp [a, hx]; linarith
  · unfold l1
    calc
      _ = ∑ i : Fin D, ((if i = a then t else 0) + (if i = b then t else 0)) := by
        apply sum_congr rfl; intro i _
        rw [hy, show x i - (x i - (if i = a then t else 0) + (if i = b then t else 0)) =
          (if i = a then t else 0) - (if i = b then t else 0) by ring]
        by_cases hi : i = a
        · subst i; simp [hab, abs_of_nonneg ht]
        · by_cases hj : i = b
          · subst i
            simp [Ne.symm hab, abs_of_nonneg ht]
          · simp [hi, hj]
      _ = _ := by simp [sum_add_distrib, two_mul]

/-- For `N ≥ 2` and `D ≥ 2`, moving `2/N` from degree one to two repairs the mean at ℓ¹ cost
`4/N`. -/
theorem move_to_two (T : Tree N D) (hN : 2 ≤ N) (hD : 2 ≤ D) :
    let y := moveFromLeaf hD (frequency T) ⟨1, by omega⟩ (2 / N)
    y ∈ meanTwo D ∧ l1 (frequency T) y = 4 / N := by
  have h := move_spec T hN hD ⟨1, by omega⟩ Nat.zero_lt_one (2 / N) (by positivity)
    le_rfl (by simp)
  exact ⟨h.1, h.2.trans (by ring)⟩

/-- For `N ≥ 2` and `D ≥ 3`, moving `1/N` from degree one to three costs only `2/N`. -/
theorem move_to_three (T : Tree N D) (hN : 2 ≤ N) (hD : 3 ≤ D) :
    let y := moveFromLeaf (by omega) (frequency T) ⟨2, by omega⟩ (1 / N)
    y ∈ meanTwo D ∧ l1 (frequency T) y = 2 / N := by
  have h := move_spec T hN (by omega) ⟨2, by omega⟩ (show 0 < (2 : ℕ) by decide)
    (1 / N) (by positivity) (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (by change (2 : ℝ) * (1 / (N : ℝ)) = 2 / (N : ℝ); ring)
  exact ⟨h.1, h.2.trans (by ring)⟩

/-- For `N ≥ 2` and degree cap two, *every* mean-two profile is at distance `4/N` from the
empirical profile. Both vectors are forced by their total mass and first moment. -/
theorem l1_cap_two {N : ℕ} (T : Tree N 2) (hN : 2 ≤ N) (y : meanTwo 2) :
    l1 (frequency T) y.val = 4 / (N : ℝ) := by
  have hx := sum_frequency T hN
  have hm := mean_frequency T hN
  have hy := y.property.2.1
  have hk := y.property.2.2
  norm_num [Fin.sum_univ_two] at hx hm hy hk
  have h₀ : frequency T 0 - y.val 0 = 2 / (N : ℝ) := by linarith
  have h₁ : frequency T 1 - y.val 1 = -(2 / (N : ℝ)) := by linarith
  have hpos : 0 ≤ 2 / (N : ℝ) := by positivity
  rw [l1, Fin.sum_univ_two, h₀, h₁, abs_neg, abs_of_nonneg hpos]
  ring

end MathlibExt.Probability.BoundedTreeDegree
