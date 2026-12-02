/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.Ring.RingNF

/-!
# Linear arrangements of simple graphs

A linear arrangement assigns each vertex a unique position in `Fin n`.
Its cost sums edge lengths. The level of a vertex counts its neighbors
to the right minus its neighbors to the left. A thistle has a neighbor
on each side.

The result for maximum arrangements is promoted from this repository's
FormalizedPapers formalization of Lluís Alemany-Puig, Juan Luis Esteban, and
Ramon Ferrer-i-Cancho, *Maximum linear arrangement: exact algorithms for
specific classes of graphs and approximation algorithms*, arXiv:2312.04487v6,
Theorem 5.4.
-/

namespace SimpleGraph

open Finset

@[expose] public section

/-- The sum of the lengths of the edges in a linear arrangement. -/
def linearArrangementCost {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ≃ Fin n) : ℤ :=
  ∑ u, ∑ v, if G.Adj u v ∧ π u < π v then |(π u : ℤ) - (π v : ℤ)| else 0

/-- The number of neighbors to the right of a vertex minus the number to its left. -/
def linearArrangementLevel {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ≃ Fin n) (u : V) : ℤ :=
  ((univ.filter fun v => G.Adj u v ∧ π u < π v).card : ℤ) -
    ((univ.filter fun v => G.Adj u v ∧ π v < π u).card : ℤ)

/-- A thistle is a vertex whose absolute level is strictly less than its degree. -/
def IsThistle {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ≃ Fin n) (v : V) : Prop :=
  |linearArrangementLevel G π v| < (G.degree v : ℤ)

/-- A vertex is in the hub bridge if it lies internally on a simple path joining the hubs. -/
def InHubBridge {V : Type*} (G : SimpleGraph V) (h g v : V) : Prop :=
  v ≠ h ∧ v ≠ g ∧ ∃ p : G.Walk h g, p.IsPath ∧ v ∈ p.support

end

namespace ArrangementProof

private def doubleCost {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ≃ Fin n) : ℤ :=
  ∑ u, ∑ v, if G.Adj u v then |(π u : ℤ) - (π v : ℤ)| else 0

private lemma double_sum_upper {V : Type*} [Fintype V] {n : ℕ} (π : V ≃ Fin n) (f : V → V → ℤ)
    (hf : ∀ u v, f u v = f v u) (hz : ∀ u, f u u = 0) :
    (∑ u, ∑ v, f u v) = 2 * ∑ u, ∑ v, if π u < π v then f u v else 0 := by
  have he (u v : V) : f u v = (if π u < π v then f u v else 0) +
      (if π v < π u then f u v else 0) := by
    rcases lt_trichotomy (π u) (π v) with hh | hh | hh
    · simp [hh, not_lt_of_ge hh.le]
    · have := π.injective hh
      subst v
      simp [hz]
    · simp [hh, not_lt_of_ge hh.le]
  have hs : (∑ u, ∑ v, if π v < π u then f u v else 0) =
      ∑ u, ∑ v, if π u < π v then f u v else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    rw [hf v u]
  calc
    _ = ∑ u, ∑ v, ((if π u < π v then f u v else 0) +
        (if π v < π u then f u v else 0)) := by
      apply sum_congr rfl
      intro u _
      exact sum_congr rfl fun v _ => he u v
    _ = _ := by simp_rw [sum_add_distrib, hs]; ring

private lemma doubleCost_eq {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ≃ Fin n) :
    doubleCost G π = 2 * linearArrangementCost G π := by
  unfold doubleCost linearArrangementCost
  rw [double_sum_upper π]
  · congr 1
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases ha : G.Adj u v <;> by_cases hl : π u < π v <;> simp [ha, hl]
  · intro u v
    simp only [G.adj_comm, abs_sub_comm (π u : ℤ) (π v : ℤ)]
  · intro u
    simp

private structure Orientation {V : Type*} (G : SimpleGraph V) where
  val : V → V → ℤ
  skew : ∀ u v, val u v = -val v u
  edge : ∀ u v, G.Adj u v → val u v = 1 ∨ val u v = -1
  nonedge : ∀ u v, ¬G.Adj u v → val u v = 0

private def Orientation.level {V : Type*} [Fintype V] {G : SimpleGraph V} (a : Orientation G) (u : V) : ℤ :=
  ∑ v, a.val u v

private def energy {V : Type*} [Fintype V] (c : V → ℤ) : ℤ := ∑ u, ∑ v, |c u - c v|

private def Orientation.IsMaximum {V : Type*} [Fintype V] {G : SimpleGraph V} (a : Orientation G) : Prop :=
  ∀ b : Orientation G, energy b.level ≤ energy a.level

private lemma Orientation.self {V : Type*} {G : SimpleGraph V} (a : Orientation G) (u : V) : a.val u u = 0 :=
  a.nonedge u u G.irrefl

private lemma Orientation.sum_level {V : Type*} [Fintype V] {G : SimpleGraph V} (a : Orientation G) :
    ∑ u, a.level u = 0 := by
  have h : (∑ u, ∑ v, a.val u v) = -(∑ u, ∑ v, a.val u v) := by
    calc
      _ = ∑ u, ∑ v, -a.val v u := by
        apply sum_congr rfl
        intro u _
        exact sum_congr rfl fun v _ => a.skew u v
      _ = -(∑ u, ∑ v, a.val v u) := by simp only [sum_neg_distrib]
      _ = _ := by congr 1; rw [sum_comm]
  change (∑ u, ∑ v, a.val u v) = 0
  omega

private lemma Orientation.abs_val {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] (a : Orientation G) (u v : V) :
    |a.val u v| = if G.Adj u v then 1 else 0 := by
  by_cases h : G.Adj u v
  · rcases a.edge u v h with h' | h' <;> simp [h, h']
  · simp [h, a.nonedge u v h]

private lemma Orientation.level_bounds {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (a : Orientation G) (u : V) :
    -(G.degree u : ℤ) ≤ a.level u ∧ a.level u ≤ G.degree u := by
  have habs : |a.level u| ≤ (G.degree u : ℤ) := by
    calc
      _ ≤ ∑ v, |a.val u v| := Finset.abs_sum_le_sum_abs _ _
      _ = (G.degree u : ℤ) := by
        simp_rw [a.abs_val]
        rw [sum_boole, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  exact abs_le.mp habs

private def Orientation.reverseEdge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (a : Orientation G) (u v : V) : Orientation G where
  val x y := if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then -a.val x y else a.val x y
  skew x y := by
    by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by tauto
      simp [h, h', a.skew x y]
    · have h' : ¬((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by tauto
      simp [h, h', a.skew x y]
  edge x y h := by
    rcases a.edge x y h with he | he <;> split_ifs <;> simp [he]
  nonedge x y h := by simp [a.nonedge x y h]

private lemma Orientation.reverseEdge_level {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (a : Orientation G) {u v : V} (hne : u ≠ v) (x : V) :
    (a.reverseEdge u v).level x =
      a.level x - (if x = u then 2 * a.val u v else 0) -
        (if x = v then 2 * a.val v u else 0) := by
  have he (y : V) : (a.reverseEdge u v).val x y = a.val x y -
      (if x = u ∧ y = v then 2 * a.val u v else 0) -
      (if x = v ∧ y = u then 2 * a.val v u else 0) := by
    by_cases hx : x = u <;> by_cases hy : y = v <;>
      by_cases hx' : x = v <;> by_cases hy' : y = u <;>
      simp_all [Orientation.reverseEdge] <;> ring
  simp_rw [Orientation.level, he, sum_sub_distrib]
  by_cases hu : x = u <;> by_cases hv : x = v <;> simp [hu, hv, hne, hne.symm]

private lemma energy_comp {V : Type*} [Fintype V] (c : V → ℤ) (e : Equiv.Perm V) : energy (c ∘ e) = energy c := by
  unfold energy
  simp only [Function.comp_apply]
  have h (u : V) : (∑ v, |c (e u) - c (e v)|) = ∑ v, |c (e u) - c v| :=
    Equiv.sum_comp e (fun v => |c (e u) - c v|)
  simp_rw [h]
  exact Equiv.sum_comp e (fun u => ∑ v, |c u - c v|)

private lemma energy_swap {V : Type*} [Fintype V] [DecidableEq V] (c : V → ℤ) (u v : V) :
    energy (c ∘ Equiv.swap u v) = energy c := energy_comp c _

private lemma abs_spread (a b x : ℤ) (h : a - b ≤ 2) :
    |a - x| + |b - x| ≤ |a - 2 - x| + |b + 2 - x| := by
  rcases le_total 0 (a - x) with h₁ | h₁ <;>
    rcases le_total 0 (b - x) with h₂ | h₂ <;>
    rcases le_total 0 (a - 2 - x) with h₃ | h₃ <;>
    rcases le_total 0 (b + 2 - x) with h₄ | h₄ <;>
    (first | rw [abs_of_nonneg h₁] | rw [abs_of_nonpos h₁]) <;>
    (first | rw [abs_of_nonneg h₂] | rw [abs_of_nonpos h₂]) <;>
    (first | rw [abs_of_nonneg h₃] | rw [abs_of_nonpos h₃]) <;>
    (first | rw [abs_of_nonneg h₄] | rw [abs_of_nonpos h₄]) <;> omega

private lemma sum_two {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℤ) {u v : V} (hne : u ≠ v) :
    ∑ x, f x = f u + f v + ∑ x ∈ (univ.erase u).erase v, f x := by
  have h₁ := sum_erase_add univ f (mem_univ u)
  have h₂ := sum_erase_add (univ.erase u) f (mem_erase.mpr ⟨hne.symm, mem_univ v⟩)
  omega

private lemma energy_split {V : Type*} [Fintype V] [DecidableEq V] (c : V → ℤ) {u v : V} (hne : u ≠ v) :
    energy c = 2 * |c u - c v| +
      2 * ∑ x ∈ (univ.erase u).erase v, (|c u - c x| + |c v - c x|) +
      ∑ x ∈ (univ.erase u).erase v,
        ∑ y ∈ (univ.erase u).erase v, |c x - c y| := by
  unfold energy
  rw [sum_two (fun x => ∑ y, |c x - c y|) hne]
  simp_rw [sum_two (fun y => |c _ - c y|) hne]
  simp only [sub_self, abs_zero, zero_add, add_zero, sum_add_distrib]
  simp_rw [abs_sub_comm (c v) (c u), abs_sub_comm (c _) (c u),
    abs_sub_comm (c _) (c v)]
  ring

private lemma energy_two_eq {V : Type*} [Fintype V] (c d : V → ℤ) {u v : V} (_hne : u ≠ v)
    (hu : d u = c v) (hv : d v = c u)
    (hrest : ∀ x, x ≠ u → x ≠ v → d x = c x) : energy d = energy c := by
  classical
  have h : d = c ∘ Equiv.swap u v := by
    funext x
    by_cases hxu : x = u
    · subst x; simpa using hu
    by_cases hxv : x = v
    · subst x; simpa using hv
    simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv, hrest x hxu hxv]
  rw [h, energy_swap]

private lemma energy_two_strict {V : Type*} [Fintype V] (c d : V → ℤ) {u v : V} (hne : u ≠ v)
    (hu : d u = c u - 2) (hv : d v = c v + 2)
    (hrest : ∀ x, x ≠ u → x ≠ v → d x = c x)
    (hgap : c u - c v < 2) : energy c < energy d := by
  classical
  rw [energy_split c hne, energy_split d hne, hu, hv]
  have hpair : |c u - c v| < |c u - 2 - (c v + 2)| := by
    rw [abs_of_nonpos (show c u - 2 - (c v + 2) ≤ 0 by omega)]
    rcases le_total 0 (c u - c v) with hh | hh
    · rw [abs_of_nonneg hh]; omega
    · rw [abs_of_nonpos hh]; omega
  have hsum : (∑ x ∈ (univ.erase u).erase v, (|c u - c x| + |c v - c x|)) ≤
      ∑ x ∈ (univ.erase u).erase v, (|c u - 2 - d x| + |c v + 2 - d x|) := by
    apply sum_le_sum
    intro x hx
    have hxu := (mem_erase.mp (mem_erase.mp hx).2).1
    have hxv := (mem_erase.mp hx).1
    rw [hrest x hxu hxv]
    exact abs_spread _ _ _ (by omega)
  have hdouble : (∑ x ∈ (univ.erase u).erase v,
      ∑ y ∈ (univ.erase u).erase v, |d x - d y|) =
      ∑ x ∈ (univ.erase u).erase v,
        ∑ y ∈ (univ.erase u).erase v, |c x - c y| := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [hrest x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1,
      hrest y (mem_erase.mp (mem_erase.mp hy).2).1 (mem_erase.mp hy).1]
  rw [hdouble]
  omega

private lemma Orientation.IsMaximum.gap {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a : Orientation G} (ha : a.IsMaximum)
    {u v : V} (huv : a.val u v = 1) : 2 ≤ a.level u - a.level v := by
  classical
  have hne : u ≠ v := by
    intro h
    subst v
    have := a.self u
    omega
  by_contra h
  have h' : a.val v u = -1 := by have := a.skew u v; omega
  have hh := energy_two_strict a.level (a.reverseEdge u v).level hne
    (by simp [a.reverseEdge_level hne, huv, hne])
    (by simp [a.reverseEdge_level hne, h', hne.symm])
    (by intro x hxu hxv; simp [a.reverseEdge_level hne, hxu, hxv]) (by omega)
  have := ha (a.reverseEdge u v)
  omega

private lemma Orientation.IsMaximum.edge_gap {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a : Orientation G} (ha : a.IsMaximum)
    {u v : V} (huv : G.Adj u v) :
    (a.val u v = 1 ∧ a.level v + 2 ≤ a.level u) ∨
      (a.val u v = -1 ∧ a.level u + 2 ≤ a.level v) := by
  classical
  rcases a.edge u v huv with h | h
  · exact Or.inl ⟨h, by have := ha.gap h; omega⟩
  · have h' : a.val v u = 1 := by have := a.skew u v; omega
    exact Or.inr ⟨h, by have := ha.gap h'; omega⟩

private lemma Orientation.IsMaximum.flip_equal {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : Orientation G} (ha : a.IsMaximum)
    {u v : V} (huv : G.Adj u v) (hg : a.level u - a.level v = 2 * a.val u v) :
    (a.reverseEdge u v).IsMaximum ∧
      (a.reverseEdge u v).level u = a.level v ∧
      (a.reverseEdge u v).level v = a.level u := by
  have hu : (a.reverseEdge u v).level u = a.level v := by
    rw [a.reverseEdge_level huv.ne]
    simp only [ite_true, ite_eq_right huv.ne, sub_zero]
    omega
  have hv : (a.reverseEdge u v).level v = a.level u := by
    rw [a.reverseEdge_level huv.ne]
    simp only [ite_eq_right huv.ne.symm, sub_zero, ite_true]
    have := a.skew u v
    omega
  refine ⟨?_, hu, hv⟩
  intro b
  rw [energy_two_eq a.level (a.reverseEdge u v).level huv.ne hu hv
    (by intro x hxu hxv; simp [a.reverseEdge_level huv.ne, hxu, hxv])]
  exact ha b

private def rankSign {n : ℕ} (i j : Fin n) : ℤ :=
  if i < j then 1 else if j < i then -1 else 0

private lemma rankSign_skew {n : ℕ} (i j : Fin n) : rankSign i j = -rankSign j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [rankSign, h, not_lt_of_ge h.le]
  · simp [rankSign]
  · simp [rankSign, h, not_lt_of_ge h.le]

open Classical in
private lemma rankSign_sum {n : ℕ} (i : Fin n) : ∑ j, rankSign i j = (n : ℤ) - 1 - 2 * i := by
  classical
  have hh (j : Fin n) : rankSign i j =
      (if i < j then 1 else 0) - (if j < i then 1 else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [rankSign, h, not_lt_of_ge h.le]
    · simp [rankSign]
    · simp [rankSign, h, not_lt_of_ge h.le]
  simp_rw [hh, sum_sub_distrib]
  rw [sum_boole, sum_boole]
  have h₁ : (univ.filter fun j => i < j) = Ioi i := by ext j; simp
  have h₂ : (univ.filter fun j => j < i) = Iio i := by ext j; simp
  rw [h₁, h₂, Fin.card_Ioi, Fin.card_Iio]
  have := i.isLt
  omega

private lemma skew_sum_sub {V : Type*} [Fintype V] (f : V → V → ℤ) (hf : ∀ u v, f u v = -f v u) (c : V → ℤ) :
    (∑ u, ∑ v, f u v * (c u - c v)) = 2 * ∑ u, c u * ∑ v, f u v := by
  simp_rw [mul_sub, sum_sub_distrib]
  have h₁ : (∑ u, ∑ v, f u v * c u) = ∑ u, c u * ∑ v, f u v := by
    simp_rw [mul_comm (f _ _) (c _), mul_sum]
  have h₂ : (∑ u, ∑ v, f u v * c v) = -(∑ u, c u * ∑ v, f u v) := by
    rw [sum_comm]
    calc
      _ = ∑ v, ∑ u, -f v u * c v := by
        apply sum_congr rfl
        intro v _
        exact sum_congr rfl fun u _ => congrArg (· * c v) (hf u v)
      _ = _ := by simp [sum_neg_distrib, mul_sum, mul_comm]
  rw [h₁, h₂]
  ring

private def Orientation.score {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (a : Orientation G) (π : V ≃ Fin n) : ℤ :=
  ∑ u, ∑ v, a.val u v * ((π v : ℤ) - (π u : ℤ))

private lemma Orientation.score_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ} (a : Orientation G)
    (π : V ≃ Fin n) : a.score π = -2 * ∑ u, (π u : ℤ) * a.level u := by
  unfold Orientation.score Orientation.level
  have h := skew_sum_sub a.val a.skew (fun u => (π u : ℤ))
  have he : (∑ u, ∑ v, a.val u v * ((π v : ℤ) - (π u : ℤ))) =
      -(∑ u, ∑ v, a.val u v * ((π u : ℤ) - (π v : ℤ))) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro u _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro v _
    ring
  rw [he, h]
  ring

private lemma rank_pair_sum {V : Type*} [Fintype V] {n : ℕ} (c : V → ℤ) (hc : ∑ u, c u = 0)
    (π : V ≃ Fin n) :
    (∑ u, ∑ v, rankSign (π u) (π v) * (c u - c v)) =
      -4 * ∑ u, (π u : ℤ) * c u := by
  rw [skew_sum_sub _ (fun u v => rankSign_skew (π u) (π v))]
  have hh (u : V) : (∑ v, rankSign (π u) (π v)) = (n : ℤ) - 1 - 2 * π u := by
    rw [Equiv.sum_comp π, rankSign_sum]
  simp_rw [hh, mul_sub, sum_sub_distrib, ← sum_mul, hc, zero_mul]
  have he : (∑ u, c u * (2 * (π u : ℤ))) = 2 * ∑ u, (π u : ℤ) * c u := by
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    ring
  rw [he]
  ring

private lemma rankSign_mul_le {n : ℕ} (i j : Fin n) (x : ℤ) : rankSign i j * x ≤ |x| := by
  unfold rankSign
  split_ifs <;> simp only [one_mul, neg_mul, zero_mul] <;>
    first | exact le_abs_self _ | exact neg_le_abs _ | exact abs_nonneg _

private lemma energy_score_le {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (a : Orientation G) (π : V ≃ Fin n) : 2 * a.score π ≤ energy a.level := by
  rw [a.score_eq]
  have h := rank_pair_sum a.level a.sum_level π
  have hh : (∑ u, ∑ v, rankSign (π u) (π v) * (a.level u - a.level v)) ≤
      energy a.level := by
    apply sum_le_sum
    intro u _
    exact sum_le_sum fun v _ => rankSign_mul_le _ _ _
  rw [h] at hh
  linarith

private lemma energy_score_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (a : Orientation G) (π : V ≃ Fin n)
    (hs : ∀ u v, π u ≤ π v → a.level v ≤ a.level u) :
    energy a.level = 2 * a.score π := by
  have he (u v : V) : rankSign (π u) (π v) * (a.level u - a.level v) =
      |a.level u - a.level v| := by
    rcases lt_trichotomy (π u) (π v) with h | h | h
    · simp [rankSign, h, abs_of_nonneg (sub_nonneg.mpr (hs _ _ h.le))]
    · have := π.injective h
      subst v
      simp [rankSign]
    · simp [rankSign, h, not_lt_of_ge h.le, abs_of_nonpos (sub_nonpos.mpr (hs _ _ h.le))]
  have h := rank_pair_sum a.level a.sum_level π
  simp_rw [he] at h
  rw [a.score_eq]
  unfold energy
  linarith

private lemma sorted_positions {V : Type*} {n : ℕ} (c : V → ℤ) (base : V ≃ Fin n) :
    ∃ π : V ≃ Fin n, ∀ u v, π u ≤ π v → c v ≤ c u := by
  let σ := Tuple.sort (fun i => -c (base.symm i))
  refine ⟨base.trans σ.symm, ?_⟩
  intro u v h
  have hh := Tuple.monotone_sort (fun i => -c (base.symm i)) h
  change -c (base.symm (σ (σ.symm (base u)))) ≤ -c (base.symm (σ (σ.symm (base v)))) at hh
  simpa using hh

private def ofArrangement {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin n) : Orientation G where
  val u v := if G.Adj u v then rankSign (π u) (π v) else 0
  skew u v := by
    by_cases h : G.Adj u v
    · simp only [ite_eq_left h, ite_eq_left h.symm]
      exact rankSign_skew _ _
    · have h' : ¬G.Adj v u := fun h' => h h'.symm
      simp [h, h']
  edge u v h := by
    have hh : π u ≠ π v := π.injective.ne h.ne
    rcases lt_or_gt_of_ne hh with h' | h'
    · simp [h, rankSign, h']
    · simp [h, rankSign, h', not_lt_of_ge h'.le]
  nonedge u v h := by simp [h]

private lemma score_le_cost {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Orientation G) (π : V ≃ Fin n) : a.score π ≤ doubleCost G π := by
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  by_cases h : G.Adj u v
  · rcases a.edge u v h with ha | ha
    · simp only [ite_eq_left h, ha, one_mul]
      rw [abs_sub_comm]
      exact le_abs_self _
    · simp only [ite_eq_left h, ha, neg_mul, one_mul, neg_sub]
      exact le_abs_self _
  · simp [h, a.nonedge u v h]

private lemma score_ofArrangement {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin n) : (ofArrangement G π).score π = doubleCost G π := by
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases h : G.Adj u v
  · have hne := π.injective.ne h.ne
    rcases lt_or_gt_of_ne hne with h' | h'
    · have hz : (π u : ℤ) ≤ π v := by exact_mod_cast h'.le
      simp [ofArrangement, h, rankSign, h', abs_of_nonpos (sub_nonpos.mpr hz)]
    · have hz : (π v : ℤ) ≤ π u := by exact_mod_cast h'.le
      simp [ofArrangement, h, rankSign, h', not_lt_of_ge h'.le,
        abs_of_nonneg (sub_nonneg.mpr hz)]
  · simp [ofArrangement, h]

private lemma maximum_orientation {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin n) (hπ : ∀ σ : V ≃ Fin n, linearArrangementCost G σ ≤ linearArrangementCost G π) :
    (ofArrangement G π).IsMaximum := by
  intro b
  obtain ⟨σ, hs⟩ := sorted_positions b.level π
  calc
    energy b.level = 2 * b.score σ := energy_score_eq b σ hs
    _ ≤ 2 * doubleCost G σ := by have := score_le_cost G b σ; omega
    _ = 4 * linearArrangementCost G σ := by rw [doubleCost_eq]; ring
    _ ≤ 4 * linearArrangementCost G π := by have := hπ σ; omega
    _ = 2 * doubleCost G π := by rw [doubleCost_eq]; ring
    _ = 2 * (ofArrangement G π).score π := by rw [score_ofArrangement]
    _ ≤ energy (ofArrangement G π).level := energy_score_le _ _

private lemma zero_path_obstruction {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : Orientation G} (ha : a.IsMaximum) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hne : u ≠ v)
    (hmid : ∀ x ∈ p.support, x ≠ u → x ≠ v → G.degree x ≤ 2)
    (hu : a.level u = 0) (hv : |a.level v| ≤ 1) : False := by
  classical
  induction p generalizing a with
  | nil => exact hne rfl
  | @cons u w v huw p ih =>
    have hp' := hp.of_cons
    have hup : u ∉ p.support := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp |>.2
    by_cases hwv : w = v
    · subst w
      rcases ha.edge_gap huw with h | h <;>
        have hh := (abs_le.mp hv) <;> omega
    have hdeg : G.degree w ≤ 2 := hmid w (by simp) huw.ne.symm hwv
    have hb := a.level_bounds w
    have hgap : a.level u - a.level w = 2 * a.val u w := by
      rcases ha.edge_gap huw with h | h <;> rcases h with ⟨he, hl⟩ <;>
        rw [he] <;> omega
    obtain ⟨hbmax, hbu, hbw⟩ := ha.flip_equal huw hgap
    apply ih hbmax hp' hwv
    · intro x hx hxw hxv
      exact hmid x (by simp [hx]) (fun hh => hup (hh ▸ hx)) hxv
    · rwa [hbw]
    · have hvw : v ≠ w := Ne.symm hwv
      simpa [a.reverseEdge_level huw.ne, hne.symm, hvw] using hv

private lemma branchless_endpoint {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.IsAcyclic) {u v : V} (huv : G.Adj u v) :
    ∃ w, ∃ p : G.Walk u w, p.IsPath ∧ ¬p.Nil ∧ p.snd = v ∧
      (∀ x ∈ p.support, x ≠ u → x ≠ w → G.degree x = 2) ∧ G.degree w ≠ 2 := by
  classical
  let s : Set ℕ := {m | ∃ w, ∃ p : G.Walk u w, p.IsPath ∧ ¬p.Nil ∧ p.snd = v ∧
    (∀ x ∈ p.support, x ≠ u → x ≠ w → G.degree x = 2) ∧ p.length = m}
  have hsfin : s.Finite := (Set.finite_le_nat (Fintype.card V)).subset (by
    rintro m ⟨w, p, hp, _, _, _, rfl⟩
    exact hp.length_lt.le)
  have hsne : s.Nonempty := by
    refine ⟨1, v, .cons huv .nil, ?_, ?_, rfl, ?_, rfl⟩
    · exact SimpleGraph.Walk.IsPath.of_adj huv
    · simp
    · intro x hx hxu hxv
      simp at hx
      tauto
  obtain ⟨m, hm, hmax⟩ := hsfin.exists_maximal hsne
  obtain ⟨w, p, hp, hpn, hps, hmid, hlen⟩ := hm
  refine ⟨w, p, hp, hpn, hps, hmid, ?_⟩
  intro hdeg
  have hcard : 1 < (G.neighborFinset w).card := by rw [G.card_neighborFinset_eq_degree, hdeg]; omega
  obtain ⟨x, hx, hxp⟩ := exists_mem_ne hcard p.penultimate
  have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx
  have hxs : x ∉ p.support := fun hh => hxp (ht.eq_penultimate_of_adj_end hp hwx hh)
  have hxnu : x ≠ u := fun hh => hxs (hh ▸ p.start_mem_support)
  have hpnew : (p.concat hwx).IsPath := hp.concat hxs hwx
  have hsnd : (p.concat hwx).snd = p.snd := by
    cases p with
    | nil => exact (hpn (by simp)).elim
    | cons h q => simp [SimpleGraph.Walk.concat, SimpleGraph.Walk.snd]
  have hnew : (p.concat hwx).length ∈ s := by
    refine ⟨x, p.concat hwx, hpnew, ?_, hsnd.trans hps, ?_, rfl⟩
    · exact fun hh => hxnu hh.eq.symm
    · intro y hy hyu hyx
      have hy' : y ∈ p.support := by
        simpa [SimpleGraph.Walk.support_concat, hyx] using hy
      by_cases hyw : y = w
      · exact hyw.symm ▸ hdeg
      · exact hmid y hy' hyu hyw
  have hbound := hmax hnew
  have hl : (p.concat hwx).length = p.length + 1 := by simp
  omega

private lemma zero_reaches_hub {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : Orientation G} (ha : a.IsMaximum) (ht : G.IsAcyclic)
    {u v : V} (hu : a.level u = 0) (huv : G.Adj u v) :
    ∃ w, ∃ p : G.Walk u w, p.IsPath ∧ ¬p.Nil ∧ p.snd = v ∧
      (∀ x ∈ p.support, x ≠ u → x ≠ w → G.degree x = 2) ∧ 3 ≤ G.degree w := by
  classical
  obtain ⟨w, p, hp, hpn, hps, hmid, hd⟩ := branchless_endpoint ht huv
  refine ⟨w, p, hp, hpn, hps, hmid, ?_⟩
  by_contra h
  have hdeg : G.degree w ≤ 1 := by omega
  have hv : |a.level w| ≤ 1 := (abs_le.mpr (a.level_bounds w)).trans (by exact_mod_cast hdeg)
  exact zero_path_obstruction ha p hp (fun hh => hpn (hp.nil_iff_eq.mpr hh))
    (fun x hx hxu hxw => (hmid x hx hxu hxw).le) hu hv

private lemma path_first_unique {V : Type*} {G : SimpleGraph V} (ht : G.IsAcyclic) {u v : V} (p q : G.Walk u v)
    (hp : p.IsPath) (hq : q.IsPath) : p.snd = q.snd := by
  have hh := (ht.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hq⟩
  exact congrArg (fun r : G.Path u v => r.val.snd) hh

private lemma zero_not_hub {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : Orientation G} (ha : a.IsMaximum) (ht : G.IsAcyclic)
    {h g : V} (hubs : ∀ x, 3 ≤ G.degree x ↔ x = h ∨ x = g)
    {u : V} (hu : a.level u = 0) : ¬3 ≤ G.degree u := by
  classical
  intro hdu
  have hcard : 1 < (G.neighborFinset u).card := by rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨v, hv⟩ := (card_pos.mp (by omega : 0 < (G.neighborFinset u).card))
  obtain ⟨w, hw, hwv⟩ := exists_mem_ne hcard v
  obtain ⟨r, p, hp, hpn, hps, _, hr⟩ := zero_reaches_hub ha ht hu ((G.mem_neighborFinset u v).mp hv)
  obtain ⟨s, q, hq, hqn, hqs, _, hs⟩ := zero_reaches_hub ha ht hu ((G.mem_neighborFinset u w).mp hw)
  have hru : r ≠ u := fun hh => hpn (hp.nil_iff_eq.mpr hh.symm)
  have hsu : s ≠ u := fun hh => hqn (hq.nil_iff_eq.mpr hh.symm)
  have hrs : r = s := by
    have hu' := (hubs u).mp hdu
    have hr' := (hubs r).mp hr
    have hs' := (hubs s).mp hs
    rcases hu' with rfl | rfl <;> rcases hr' with rfl | rfl <;>
      rcases hs' with rfl | rfl <;> tauto
  subst s
  have := path_first_unique ht p q hp hq
  exact hwv (hqs.symm.trans (this.symm.trans hps))

private lemma path_common_first {V : Type*} {G : SimpleGraph V} (ht : G.IsAcyclic) {u r s x : V}
    (p : G.Walk u r) (q : G.Walk u s) (hp : p.IsPath) (hq : q.IsPath)
    (hxp : x ∈ p.support) (hxq : x ∈ q.support) (hxu : x ≠ u) : p.snd = q.snd := by
  classical
  have hh := path_first_unique ht (p.takeUntil x hxp) (q.takeUntil x hxq)
    (hp.takeUntil hxp) (hq.takeUntil hxq)
  simpa only [SimpleGraph.Walk.snd_takeUntil hxu] using hh

private lemma join_paths {V : Type*} {G : SimpleGraph V} (ht : G.IsAcyclic) {u r s : V}
    (p : G.Walk u r) (q : G.Walk u s) (hp : p.IsPath) (hq : q.IsPath)
    (hf : p.snd ≠ q.snd) : (p.reverse.append q).IsPath := by
  classical
  apply SimpleGraph.Walk.IsPath.mk'
  rw [SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨hp.reverse.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hx y hy he
  subst y
  have hxp : x ∈ p.support := by simpa using hx
  have hxq : x ∈ q.support := List.mem_of_mem_tail hy
  have hxu : x ≠ u := by
    intro he
    have hn := hq.support_nodup
    rw [← q.cons_tail_support, List.nodup_cons] at hn
    exact hn.1 (he ▸ hy)
  exact hf (path_common_first ht p q hp hq hxp hxq hxu)

private lemma Orientation.level_neighbor_sum {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (a : Orientation G) (u : V) :
    a.level u = ∑ v ∈ G.neighborFinset u, a.val u v := by
  apply (sum_subset (subset_univ _ ) ?_).symm
  intro v _ hv
  exact a.nonedge _ _ (fun h => hv ((G.mem_neighborFinset _ _).mpr h))

private lemma Orientation.level_leaf {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (a : Orientation G) {u : V} (hdeg : G.degree u = 1) :
    |a.level u| = 1 := by
  obtain ⟨v, hv⟩ := card_eq_one.mp (show (G.neighborFinset u).card = 1 by
    rw [G.card_neighborFinset_eq_degree, hdeg])
  rw [a.level_neighbor_sum, hv, sum_singleton, a.abs_val, ite_eq_left]
  exact (G.mem_neighborFinset _ _).mp (hv ▸ mem_singleton_self v)

private lemma Orientation.level_degree_two {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (a : Orientation G) {u : V} (hdeg : G.degree u = 2) :
    a.level u = -2 ∨ a.level u = 0 ∨ a.level u = 2 := by
  classical
  obtain ⟨v, w, hvw, hs⟩ := card_eq_two.mp (show (G.neighborFinset u).card = 2 by
    rw [G.card_neighborFinset_eq_degree, hdeg])
  have huv : G.Adj u v := (G.mem_neighborFinset _ _).mp (hs ▸ mem_insert_self _ _)
  have huw : G.Adj u w := (G.mem_neighborFinset _ _).mp (hs ▸ mem_insert_of_mem (mem_singleton_self _))
  rw [a.level_neighbor_sum, hs, sum_pair hvw]
  rcases a.edge u v huv with hh | hh <;>
    rcases a.edge u w huw with hh' | hh' <;> simp [hh, hh']

private lemma zero_degree_two {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : Orientation G} (ha : a.IsMaximum) (ht : G.IsTree)
    {h g : V} (hubs : ∀ x, 3 ≤ G.degree x ↔ x = h ∨ x = g)
    {u : V} (hu : a.level u = 0) : G.degree u = 2 := by
  classical
  have hle := zero_not_hub ha ht.isAcyclic hubs hu
  have hpos : 0 < G.degree u := by
    by_cases he : u = h
    · subst u; have := (hubs h).mpr (Or.inl rfl); omega
    · exact (ht.connected u h).degree_pos_left he
  have hne : G.degree u ≠ 1 := by
    intro hh
    have := a.level_leaf hh
    simp [hu] at this
  omega

private lemma zero_bridge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : Orientation G} (ha : a.IsMaximum) (ht : G.IsTree)
    {h g : V} (hubs : ∀ x, 3 ≤ G.degree x ↔ x = h ∨ x = g)
    {u : V} (hu : a.level u = 0) :
    u ≠ h ∧ u ≠ g ∧ ∃ p : G.Walk h g, p.IsPath ∧ u ∈ p.support := by
  classical
  have hd := zero_degree_two ha ht hubs hu
  have hnh : u ≠ h := by intro he; have := (hubs u).mpr (Or.inl he); omega
  have hng : u ≠ g := by intro he; have := (hubs u).mpr (Or.inr he); omega
  obtain ⟨v, w, hvw, hs⟩ := card_eq_two.mp (show (G.neighborFinset u).card = 2 by
    rw [G.card_neighborFinset_eq_degree, hd])
  have huv : G.Adj u v := (G.mem_neighborFinset _ _).mp (hs ▸ mem_insert_self _ _)
  have huw : G.Adj u w := (G.mem_neighborFinset _ _).mp (hs ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨r, p, hp, hpn, hps, _, hr⟩ := zero_reaches_hub ha ht.isAcyclic hu huv
  obtain ⟨s, q, hq, hqn, hqs, _, hs⟩ := zero_reaches_hub ha ht.isAcyclic hu huw
  have hrs : r ≠ s := by
    intro he
    subst s
    have hh := path_first_unique ht.isAcyclic p q hp hq
    exact hvw (hps.symm.trans (hh.trans hqs))
  have hf : p.snd ≠ q.snd := by rwa [hps, hqs]
  have hjoin := join_paths ht.isAcyclic p q hp hq hf
  have hum : u ∈ (p.reverse.append q).support :=
    (p.reverse.support_subset_support_append_left q) (by simp)
  refine ⟨hnh, hng, ?_⟩
  rcases (hubs r).mp hr with rfl | rfl <;>
    rcases (hubs s).mp hs with rfl | rfl
  · exact (hrs rfl).elim
  · exact ⟨p.reverse.append q, hjoin, hum⟩
  · exact ⟨(p.reverse.append q).reverse, hjoin.reverse,
      by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hum⟩
  · exact (hrs rfl).elim

private lemma start_not_drop {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r s x : V} (p : G.Walk r s) (hp : p.IsPath)
    (hx : x ∈ p.support) (hxr : x ≠ r) : r ∉ (p.dropUntil x hx).support := by
  intro hr
  have hh : ((p.takeUntil x hx).append (p.dropUntil x hx)).IsPath := by
    simpa only [p.take_spec] using hp
  exact hh.ne_of_mem_support_of_append hxr.symm (p.takeUntil x hx).start_mem_support hr rfl

private lemma internal_subpath {V : Type*} {G : SimpleGraph V} {h g u v : V} (p : G.Walk h g) (hp : p.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ p.support)
    (huh : u ≠ h) (hug : u ≠ g) (hvh : v ≠ h) (hvg : v ≠ g) :
    ∃ q : G.Walk u v, q.IsPath ∧ ∀ x ∈ q.support, x ≠ h ∧ x ≠ g := by
  classical
  by_cases hvpre : v ∈ (p.takeUntil u hu).support
  · let q := (p.takeUntil u hu).dropUntil v hvpre
    have hq : q.IsPath := (hp.takeUntil hu).dropUntil hvpre
    refine ⟨q.reverse, hq.reverse, ?_⟩
    intro x hx
    have hxq : x ∈ ((p.takeUntil u hu).dropUntil v hvpre).support := by
      simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hx
    refine ⟨?_, ?_⟩
    · intro he
      exact start_not_drop (p.takeUntil u hu) (hp.takeUntil hu) hvpre hvh (he ▸ hxq)
    · intro he
      have hm := (p.takeUntil u hu).support_dropUntil_subset_support hvpre hxq
      exact SimpleGraph.Walk.endpoint_notMem_support_takeUntil hp hu hug.symm (he ▸ hm)
  · have hvpost : v ∈ (p.dropUntil u hu).support := by
      have hh : v ∈ ((p.takeUntil u hu).append (p.dropUntil u hu)).support := by
        simpa only [p.take_spec] using hv
      exact ((SimpleGraph.Walk.mem_support_append_iff _ _).mp hh).resolve_left hvpre
    let q := (p.dropUntil u hu).takeUntil v hvpost
    have hq := (hp.dropUntil hu).takeUntil hvpost
    refine ⟨q, hq, ?_⟩
    intro x hx
    change x ∈ ((p.dropUntil u hu).takeUntil v hvpost).support at hx
    refine ⟨?_, ?_⟩
    · intro he
      have hm := (p.dropUntil u hu).support_takeUntil_subset_support hvpost hx
      exact start_not_drop p hp hu huh (he ▸ hm)
    · intro he
      exact SimpleGraph.Walk.endpoint_notMem_support_takeUntil (hp.dropUntil hu) hvpost hvg.symm
        (he ▸ hx)

private lemma zero_unique {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : Orientation G} (ha : a.IsMaximum) (ht : G.IsTree)
    {h g : V} (hubs : ∀ x, 3 ≤ G.degree x ↔ x = h ∨ x = g)
    {u v : V} (hu : a.level u = 0) (hv : a.level v = 0) : u = v := by
  classical
  obtain ⟨huh, hug, p, hp, hup⟩ := zero_bridge ha ht hubs hu
  obtain ⟨hvh, hvg, p', hp', hvp'⟩ := zero_bridge ha ht hubs hv
  have he : p' = p := congrArg Subtype.val ((ht.isAcyclic.subsingleton_path _ _).elim ⟨p', hp'⟩ ⟨p, hp⟩)
  have hvp : v ∈ p.support := he ▸ hvp'
  obtain ⟨q, hq, hqavoid⟩ := internal_subpath p hp hup hvp huh hug hvh hvg
  by_contra hne
  apply zero_path_obstruction ha q hq hne ?_ hu (by simp [hv])
  intro x hx _ _
  have hh := hqavoid x hx
  have hnot : ¬3 ≤ G.degree x := fun hdx => ((hubs x).mp hdx).elim hh.1 hh.2
  omega

private def Orientation.neg {V : Type*} {G : SimpleGraph V} (a : Orientation G) : Orientation G where
  val u v := -a.val u v
  skew u v := by rw [a.skew u v]
  edge u v h := by rcases a.edge u v h with he | he <;> simp [he]
  nonedge u v h := by simp [a.nonedge u v h]

private lemma Orientation.neg_level {V : Type*} [Fintype V] {G : SimpleGraph V}
    (a : Orientation G) (u : V) : a.neg.level u = -a.level u := by
  simp [Orientation.level, Orientation.neg, sum_neg_distrib]

private lemma Orientation.IsMaximum.neg {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a : Orientation G} (ha : a.IsMaximum) : a.neg.IsMaximum := by
  intro b
  have he : energy a.neg.level = energy a.level := by
    unfold energy
    simp_rw [a.neg_level, neg_sub_neg, abs_sub_comm]
  rw [he]
  exact ha b

private lemma Orientation.exists_negative {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (a : Orientation G) {u : V}
    (h : a.level u ≠ G.degree u) : ∃ v, G.Adj u v ∧ a.val u v = -1 := by
  by_contra hn
  have he : a.level u = G.degree u := by
    rw [a.level_neighbor_sum]
    have hh : ∀ v ∈ G.neighborFinset u, a.val u v = 1 := by
      intro v hv
      have hv' := (G.mem_neighborFinset _ _).mp hv
      exact (a.edge u v hv').resolve_right (fun he => hn ⟨v, hv', he⟩)
    rw [sum_congr rfl hh]
    simp [G.card_neighborFinset_eq_degree]
  exact h he

private lemma Orientation.saturated_of_edges {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (a : Orientation G) {u : V}
    (h : ∀ v, G.Adj u v → a.val u v = 1) : a.level u = G.degree u := by
  rw [a.level_neighbor_sum]
  rw [sum_congr rfl (fun v hv => h v ((G.mem_neighborFinset _ _).mp hv))]
  simp [G.card_neighborFinset_eq_degree]

private lemma Orientation.single_incoming {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (a : Orientation G) {u v : V}
    (huv : G.Adj u v) (hval : a.val u v = -1)
    (h : ∀ w, G.Adj u w → w ≠ v → a.val u w = 1) : a.level u = (G.degree u : ℤ) - 2 := by
  classical
  have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset _ _).mpr huv
  rw [a.level_neighbor_sum, ← sum_erase_add _ _ hv, hval]
  have hs : (∑ w ∈ (G.neighborFinset u).erase v, a.val u w) =
      ((G.neighborFinset u).erase v).card := by
    rw [sum_congr rfl (fun w hw => h w ((G.mem_neighborFinset _ _).mp (mem_erase.mp hw).2)
      (mem_erase.mp hw).1)]
    simp
  rw [hs, card_erase_of_mem hv, G.card_neighborFinset_eq_degree]
  have := huv.degree_pos_left
  omega

private lemma adjacent_no_zero {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : Orientation G} (ha : a.IsMaximum) (ht : G.IsTree)
    {h g : V} (hhg : G.Adj h g) (hubs : ∀ x, 3 ≤ G.degree x ↔ x = h ∨ x = g) :
    ∀ x, a.level x ≠ 0 := by
  classical
  intro x hx
  obtain ⟨hxh, hxg, p, hp, hxp⟩ := zero_bridge ha ht hubs hx
  have he : p = hhg.toWalk := congrArg Subtype.val
    ((ht.isAcyclic.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨hhg.toWalk, SimpleGraph.Walk.IsPath.of_adj hhg⟩)
  rw [he] at hxp
  simp [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons, hxh, hxg] at hxp

private lemma low_levels {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : Orientation G} (ha : a.IsMaximum) (ht : G.IsTree)
    {h g : V} (hhg : G.Adj h g) (hubs : ∀ x, 3 ≤ G.degree x ↔ x = h ∨ x = g)
    {u : V} (huh : u ≠ h) (hug : u ≠ g) :
    (a.level u = 2 ∨ a.level u = 1 ∨ a.level u = -1 ∨ a.level u = -2) ∧
      |a.level u| = G.degree u := by
  classical
  have hp : 0 < G.degree u := (ht.connected u h).degree_pos_left huh
  have hl : ¬3 ≤ G.degree u := fun hd => ((hubs u).mp hd).elim huh hug
  have hz := adjacent_no_zero ha ht hhg hubs u
  have hd : G.degree u = 1 ∨ G.degree u = 2 := by omega
  rcases hd with hd | hd
  · have hab := a.level_leaf hd
    have he := (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hab
    exact ⟨by tauto, by simpa [hd] using hab⟩
  · have he := a.level_degree_two hd
    rcases he with he | he | he
    · exact ⟨by tauto, by simp [he, hd]⟩
    · exact (hz he).elim
    · exact ⟨by tauto, by simp [he, hd]⟩

private lemma positive_mixed_configuration {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : Orientation G} (ha : a.IsMaximum)
    {h g : V} (hubs : ∀ x, 3 ≤ G.degree x ↔ x = h ∨ x = g)
    (hpos : 0 < a.level h) (hmixed : a.level h ≠ G.degree h) :
    G.Adj h g ∧ a.val h g = -1 ∧ a.level h = (G.degree h : ℤ) - 2 ∧
      a.level g = G.degree g ∧ G.degree h ≤ G.degree g := by
  classical
  obtain ⟨v, hv, hval⟩ := a.exists_negative hmixed
  have hvgap : a.level h + 2 ≤ a.level v := by
    have hh : a.val v h = 1 := by have := a.skew h v; omega
    have := ha.gap hh
    omega
  have hvhub : 3 ≤ G.degree v := by have := (a.level_bounds v).2; omega
  have hvg : v = g := ((hubs v).mp hvhub).resolve_left hv.ne.symm
  subst v
  have hothers : ∀ w, G.Adj h w → w ≠ g → a.val h w = 1 := by
    intro w hw hwg
    rcases a.edge h w hw with he | he
    · exact he
    · have hh : a.val w h = 1 := by have := a.skew h w; omega
      have hgap := ha.gap hh
      have hwdeg : 3 ≤ G.degree w := by have := (a.level_bounds w).2; omega
      exact ((hubs w).mp hwdeg).elim (fun he => (hw.ne.symm he).elim) (fun he => (hwg he).elim)
  have hhlev := a.single_incoming hv hval hothers
  have hglev : a.level g = G.degree g := by
    apply a.saturated_of_edges
    intro w hw
    rcases a.edge g w hw with he | he
    · exact he
    · have hh : a.val w g = 1 := by have := a.skew g w; omega
      have hgap := ha.gap hh
      have hwdeg : 3 ≤ G.degree w := by have := (a.level_bounds w).2; omega
      rcases (hubs w).mp hwdeg with heq | heq
      · subst w; omega
      · exact (hw.ne.symm heq).elim
  exact ⟨hv, hval, hhlev, hglev, by omega⟩

private def edgeSide {V : Type*} (G : SimpleGraph V) (h g : V) : Set V :=
  {x | (G.deleteEdges {s(h, g)}).Reachable h x}

private lemma edgeSide_left {V : Type*} (G : SimpleGraph V) (h g : V) : h ∈ edgeSide G h g :=
  SimpleGraph.Reachable.refl _

private lemma edgeSide_right {V : Type*} {G : SimpleGraph V}
    (ht : G.IsAcyclic) {h g : V} (hhg : G.Adj h g) : g ∉ edgeSide G h g :=
  (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ht hhg)

private lemma edgeSide_cross {V : Type*} {G : SimpleGraph V}
    {h g u v : V} (hu : u ∈ edgeSide G h g) (hv : v ∉ edgeSide G h g)
    (huv : G.Adj u v) : s(u, v) = s(h, g) := by
  classical
  by_contra he
  apply hv
  exact hu.trans (SimpleGraph.Adj.reachable (G := G.deleteEdges {s(h, g)})
    (by simp [huv, he]))

private lemma edgeSide_neighbors {V : Type*} {G : SimpleGraph V} (ht : G.IsAcyclic) {h g x y : V} (hhg : G.Adj h g)
    (hx : x ∈ edgeSide G h g) (hxy : G.Adj x y) :
    y ∈ edgeSide G h g ∨ (x = h ∧ y = g) := by
  classical
  by_cases hy : y ∈ edgeSide G h g
  · exact Or.inl hy
  · have he := edgeSide_cross hx hy hxy
    have he' : (x = h ∧ y = g) ∨ (x = g ∧ y = h) := by simpa only [Sym2.eq_iff] using he
    rcases he' with he' | ⟨rfl, rfl⟩
    · exact Or.inr he'
    · exact (edgeSide_right ht hhg hx).elim

private lemma side_tree {V : Type*} {G : SimpleGraph V} (ht : G.IsTree) {h g : V} (_hhg : G.Adj h g) :
    (G.induce (edgeSide G h g)).IsTree := by
  classical
  have hnon : Nonempty (edgeSide G h g) := ⟨⟨h, edgeSide_left G h g⟩⟩
  refine { connected := { preconnected := ?_, nonempty := hnon }, isAcyclic := ht.isAcyclic.induce _ }
  intro x y
  obtain ⟨p⟩ := x.property.symm.trans y.property
  let f : G.deleteEdges {s(h, g)} →g G := SimpleGraph.Hom.ofLE (G.deleteEdges_le _)
  have hm : ∀ z ∈ (p.map f).support, z ∈ edgeSide G h g := by
    intro z hz
    have hz' : z ∈ p.support := by
      rw [SimpleGraph.Walk.support_map] at hz
      rcases List.mem_map.mp hz with ⟨z', hz', hzz⟩
      change z' = z at hzz
      exact hzz ▸ hz'
    exact x.property.trans ((p.takeUntil z hz').reachable)
  exact ⟨((p.map f).induce _ hm).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩

private lemma side_degree {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.IsAcyclic) {h g : V} (hhg : G.Adj h g)
    [DecidablePred (· ∈ edgeSide G h g)] (x : edgeSide G h g) :
    ((G.induce (edgeSide G h g)).degree x : ℤ) =
      (G.degree x : ℤ) - if x.val = h then 1 else 0 := by
  by_cases hx : x.val = h
  · have hs : ((G.induce (edgeSide G h g)).neighborFinset x).map (.subtype (· ∈ edgeSide G h g)) =
        (G.neighborFinset x.val).erase g := by
      rw [G.map_neighborFinset_induce]
      ext y
      simp only [mem_inter, mem_erase, Set.mem_toFinset, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hy, hys⟩
        exact ⟨fun he => edgeSide_right ht hhg (he ▸ hys), hy⟩
      · rintro ⟨hyg, hy⟩
        refine ⟨hy, ?_⟩
        rcases edgeSide_neighbors ht hhg x.property hy with hh | ⟨_, he⟩
        · exact hh
        · exact (hyg he).elim
    have hc := congrArg Finset.card hs
    have hgmem : g ∈ G.neighborFinset x.val := by simpa [hx] using hhg
    rw [card_map, card_erase_of_mem hgmem, G.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hd : 0 < G.degree x.val := by rw [hx]; exact hhg.degree_pos_left
    rw [hc, ite_eq_left hx]
    omega
  · have hn : G.neighborSet x.val ⊆ edgeSide G h g := by
      intro y hy
      exact (edgeSide_neighbors ht hhg x.property hy).resolve_right (fun hh => hx hh.1)
    rw [SimpleGraph.degree_induce_of_neighborSet_subset hn, ite_eq_right hx, sub_zero]

private lemma tree_excess {W : Type*} [Fintype W] (T : SimpleGraph W)
    [DecidableRel T.Adj] (ht : T.IsTree) : ∑ x, ((T.degree x : ℤ) - 2) = -2 := by
  classical
  have h₁ := T.sum_degrees_eq_twice_card_edges
  have h₂ := ht.card_edgeFinset
  have hz : (∑ x, (T.degree x : ℤ)) = 2 * (T.edgeFinset.card : ℤ) := by exact_mod_cast h₁
  have hn : (T.edgeFinset.card : ℤ) + 1 = Fintype.card W := by exact_mod_cast h₂
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  omega

private lemma side_excess {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.IsTree) {h g : V} (hhg : G.Adj h g)
    [DecidablePred (· ∈ edgeSide G h g)] :
    ∑ x : edgeSide G h g, ((G.degree x.val : ℤ) - 2) = -1 := by
  classical
  have hs := tree_excess (G.induce (edgeSide G h g)) (side_tree ht hhg)
  simp_rw [side_degree ht.isAcyclic hhg] at hs
  have he (x : edgeSide G h g) : (G.degree x.val : ℤ) - (if x.val = h then 1 else 0) - 2 =
      ((G.degree x.val : ℤ) - 2) - if x.val = h then 1 else 0 := by ring
  simp_rw [he, sum_sub_distrib] at hs
  have hone : (∑ x : edgeSide G h g, if x.val = h then (1 : ℤ) else 0) = 1 := by
    let hh : edgeSide G h g := ⟨h, edgeSide_left G h g⟩
    have hx (x : edgeSide G h g) : x.val = h ↔ x = hh := by
      constructor
      · exact fun h' => Subtype.ext h'
      · exact fun h' => congrArg Subtype.val h'
    simp_rw [hx]
    simp
  rw [hone] at hs
  rw [sum_sub_distrib]
  linarith

private def smallLevel (x : ℤ) : Prop := x = -2 ∨ x = -1 ∨ x = 1 ∨ x = 2

private def levelSign (x : ℤ) : ℤ := if 0 < x then 1 else -1

private def extraSign (x : ℤ) : ℤ := x - levelSign x

private lemma small_sign_bounds {x : ℤ} (hx : smallLevel x) :
    2 * levelSign x ≤ x + 2 - |x| ∧ 2 * extraSign x ≤ x + 2 - |x| := by
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num [levelSign, extraSign]

private lemma small_cross {x y : ℤ} (hx : smallLevel x) (hy : smallLevel y) :
    |x + y| - |x - y| = 2 * (levelSign x * levelSign y + extraSign x * extraSign y) := by
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;> norm_num [levelSign, extraSign]

private lemma small_own_gain {D x : ℤ} (hD : 3 ≤ D) (hx : smallLevel x) :
    |D - x| - |D - 2 - x| ≥ -x := by
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases le_total 0 (D - 2 - (2 : ℤ)) with hh | hh <;>
    simp only [abs_of_nonneg (by omega : 0 ≤ D - -2),
      abs_of_nonneg (by omega : 0 ≤ D - 2 - -2),
      abs_of_nonneg (by omega : 0 ≤ D - -1),
      abs_of_nonneg (by omega : 0 ≤ D - 2 - -1),
      abs_of_nonneg (by omega : 0 ≤ D - 1),
      abs_of_nonneg (by omega : 0 ≤ D - 2 - 1),
      abs_of_nonneg (by omega : 0 ≤ D - 2)] <;>
    first | omega | (rw [abs_of_nonneg hh]; omega) | (rw [abs_of_nonpos hh]; omega)

private lemma small_other_gain {D x : ℤ} (hD : 3 ≤ D) (hx : smallLevel x) :
    |-D - x| - |D - 2 - x| ≥ x + 2 - |x| := by
  have hneg : -D - x ≤ 0 := by rcases hx with rfl | rfl | rfl | rfl <;> omega
  rw [abs_of_nonpos hneg]
  rcases hx with rfl | rfl | rfl | rfl
  · rw [abs_of_nonneg (by omega : 0 ≤ D - 2 - -2)]
    norm_num
  · rw [abs_of_nonneg (by omega : 0 ≤ D - 2 - -1)]
    norm_num
    omega
  · rw [abs_of_nonneg (by omega : 0 ≤ D - 2 - 1)]
    norm_num
    omega
  · rcases le_total 0 (D - 2 - 2) with hh | hh
    · rw [abs_of_nonneg hh]; norm_num; omega
    · rw [abs_of_nonpos hh]; norm_num; omega

private lemma small_large_gain {E x : ℤ} (hE : 3 ≤ E) (hx : smallLevel x) :
    |E + x| - |E - x| = 2 * x := by
  have h₁ : 0 ≤ E + x := by rcases hx with rfl | rfl | rfl | rfl <;> omega
  have h₂ : 0 ≤ E - x := by rcases hx with rfl | rfl | rfl | rfl <;> omega
  rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
  ring

private lemma signs_sum_nonpos {V : Type*} (c : V → ℤ) (s : Finset V)
    (hc : ∀ x ∈ s, smallLevel (c x))
    (hbal : (∑ x ∈ s, c x) = ∑ x ∈ s, (|c x| - 2)) :
    (∑ x ∈ s, levelSign (c x)) ≤ 0 ∧ (∑ x ∈ s, extraSign (c x)) ≤ 0 := by
  have h₁ := sum_le_sum (s := s) (fun x hx => (small_sign_bounds (hc x hx)).1)
  have h₂ := sum_le_sum (s := s) (fun x hx => (small_sign_bounds (hc x hx)).2)
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib] at h₁ h₂ hbal
  constructor <;> linarith

private lemma cross_sum_nonneg {V : Type*} (c : V → ℤ) (s t : Finset V)
    (hs : ∀ x ∈ s, smallLevel (c x)) (ht : ∀ x ∈ t, smallLevel (c x))
    (hbs : (∑ x ∈ s, c x) = ∑ x ∈ s, (|c x| - 2))
    (hbt : (∑ x ∈ t, c x) = ∑ x ∈ t, (|c x| - 2)) :
    (∑ x ∈ s, ∑ y ∈ t, |c x - c y|) ≤ ∑ x ∈ s, ∑ y ∈ t, |c x + c y| := by
  obtain ⟨hs₁, hs₂⟩ := signs_sum_nonpos c s hs hbs
  obtain ⟨ht₁, ht₂⟩ := signs_sum_nonpos c t ht hbt
  have he : (∑ x ∈ s, ∑ y ∈ t, (|c x + c y| - |c x - c y|)) =
      2 * ((∑ x ∈ s, levelSign (c x)) * (∑ y ∈ t, levelSign (c y)) +
        (∑ x ∈ s, extraSign (c x)) * (∑ y ∈ t, extraSign (c y))) := by
    calc
      _ = ∑ x ∈ s, ∑ y ∈ t, 2 * (levelSign (c x) * levelSign (c y) +
          extraSign (c x) * extraSign (c y)) := by
        apply sum_congr rfl
        intro x hx
        exact sum_congr rfl (fun y hy => small_cross (hs x hx) (ht y hy))
      _ = _ := by simp only [← mul_sum, sum_add_distrib, ← sum_mul]
  have hnon : 0 ≤ (∑ x ∈ s, levelSign (c x)) * (∑ y ∈ t, levelSign (c y)) +
      (∑ x ∈ s, extraSign (c x)) * (∑ y ∈ t, extraSign (c y)) :=
    add_nonneg (mul_nonneg_of_nonpos_of_nonpos hs₁ ht₁) (mul_nonneg_of_nonpos_of_nonpos hs₂ ht₂)
  simp_rw [sum_sub_distrib] at he
  linarith

private lemma energy_partition {V : Type*} [Fintype V] (c : V → ℤ) (s t : Finset V) (h g : V)
    (hpart : ∀ f : V → ℤ, ∑ x, f x = f h + f g + ∑ x ∈ s, f x + ∑ x ∈ t, f x) :
    energy c = 2 * |c h - c g| +
      2 * (∑ x ∈ s, (|c h - c x| + |c g - c x|)) +
      2 * (∑ x ∈ t, (|c h - c x| + |c g - c x|)) +
      (∑ x ∈ s, ∑ y ∈ s, |c x - c y|) +
      (∑ x ∈ t, ∑ y ∈ t, |c x - c y|) +
      2 * (∑ x ∈ s, ∑ y ∈ t, |c x - c y|) := by
  unfold energy
  rw [hpart]
  simp_rw [hpart (fun y => |c _ - c y|)]
  simp only [sub_self, abs_zero, zero_add, add_zero, sum_add_distrib]
  have hx : (∑ x ∈ t, ∑ y ∈ s, |c x - c y|) = ∑ x ∈ s, ∑ y ∈ t, |c x - c y| := by
    rw [sum_comm]
    simp_rw [abs_sub_comm]
  rw [hx]
  simp_rw [abs_sub_comm (c g) (c h), abs_sub_comm (c _) (c h), abs_sub_comm (c _) (c g)]
  ring

private lemma energy_side_strict {V : Type*} [Fintype V] (c d : V → ℤ) (s t : Finset V) (h g : V) (D E : ℤ)
    (hpart : ∀ f : V → ℤ, ∑ x, f x = f h + f g + ∑ x ∈ s, f x + ∑ x ∈ t, f x)
    (hD : 3 ≤ D) (hE : D ≤ E) (ch : c h = D - 2) (cg : c g = E)
    (dh : d h = -D) (dg : d g = E)
    (hs : ∀ x ∈ s, smallLevel (c x) ∧ d x = -c x)
    (ht : ∀ x ∈ t, smallLevel (c x) ∧ d x = c x)
    (hss : (∑ x ∈ s, c x) = 1 - D) (htt : (∑ x ∈ t, c x) = 1 - E)
    (hbs : (∑ x ∈ s, c x) = ∑ x ∈ s, (|c x| - 2))
    (hbt : (∑ x ∈ t, c x) = ∑ x ∈ t, (|c x| - 2)) : energy c < energy d := by
  have hown : -(∑ x ∈ s, c x) ≤ ∑ x ∈ s, (|d h - d x| - |c h - c x|) := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro x hx
    rw [dh, ch, (hs x hx).2, neg_sub_neg, abs_sub_comm (c x) D]
    exact small_own_gain hD (hs x hx).1
  have hlarge : (∑ x ∈ s, (|d g - d x| - |c g - c x|)) = 2 * ∑ x ∈ s, c x := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [dg, cg, (hs x hx).2, sub_neg_eq_add]
    exact small_large_gain (by omega) (hs x hx).1
  have hother : 0 ≤ ∑ x ∈ t, (|d h - d x| - |c h - c x|) := by
    have hh := sum_le_sum (s := t) (fun x hx => small_other_gain hD (ht x hx).1)
    have he : (∑ x ∈ t, (c x + 2 - |c x|)) = 0 := by
      simp only [sum_sub_distrib, sum_add_distrib] at hbt ⊢
      omega
    rw [he] at hh
    have heq : (∑ x ∈ t, (|d h - d x| - |c h - c x|)) =
        ∑ x ∈ t, (|-D - c x| - |D - 2 - c x|) := by
      apply sum_congr rfl
      intro x hx
      rw [dh, ch, (ht x hx).2]
    rw [heq]
    exact hh
  have hrest : (∑ x ∈ t, |d g - d x|) = ∑ x ∈ t, |c g - c x| := by
    apply sum_congr rfl
    intro x hx
    rw [dg, cg, (ht x hx).2]
  have haa : (∑ x ∈ s, ∑ y ∈ s, |d x - d y|) = ∑ x ∈ s, ∑ y ∈ s, |c x - c y| := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [(hs x hx).2, (hs y hy).2, neg_sub_neg, abs_sub_comm]
  have hbb : (∑ x ∈ t, ∑ y ∈ t, |d x - d y|) = ∑ x ∈ t, ∑ y ∈ t, |c x - c y| := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [(ht x hx).2, (ht y hy).2]
  have hab : (∑ x ∈ s, ∑ y ∈ t, |c x - c y|) ≤ ∑ x ∈ s, ∑ y ∈ t, |d x - d y| := by
    have hh := cross_sum_nonneg c s t (fun x hx => (hs x hx).1)
      (fun x hx => (ht x hx).1) hbs hbt
    convert hh using 1
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [(hs x hx).2, (ht y hy).2, sub_eq_add_neg, ← neg_add, abs_neg]
  have hpair : |d h - d g| - |c h - c g| = 2 * D - 2 := by
    rw [dh, dg, ch, cg, abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
    ring
  rw [energy_partition c s t h g hpart, energy_partition d s t h g hpart, haa, hbb]
  simp_rw [sum_add_distrib]
  simp only [sum_sub_distrib] at hown hlarge hother
  linarith

private lemma edgeSide_complement {V : Type*} {G : SimpleGraph V} (ht : G.IsTree) {h g : V} (hhg : G.Adj h g) (x : V) :
    x ∈ edgeSide G g h ↔ x ∉ edgeSide G h g := by
  classical
  have hswap : G.deleteEdges {s(g, h)} = G.deleteEdges {s(h, g)} := by
    rw [show s(g, h) = s(h, g) from Sym2.eq_swap]
  constructor
  · intro hx hx'
    apply edgeSide_right ht.isAcyclic hhg
    change (G.deleteEdges {s(h, g)}).Reachable h g
    change (G.deleteEdges {s(g, h)}).Reachable g x at hx
    rw [hswap] at hx
    exact hx'.trans hx.symm
  · intro hx
    have reach_split {u v : V} (hu : u ∈ edgeSide G h g ∨ u ∈ edgeSide G g h)
        (p : G.Walk u v) : v ∈ edgeSide G h g ∨ v ∈ edgeSide G g h := by
      induction p with
      | nil => exact hu
      | @cons u w v huw p ih =>
        apply ih
        by_cases he : s(u, w) = s(h, g)
        · have he' : (u = h ∧ w = g) ∨ (u = g ∧ w = h) := by simpa only [Sym2.eq_iff] using he
          rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (edgeSide_left G _ _)
          · exact Or.inl (edgeSide_left G _ _)
        · have hedel : (G.deleteEdges {s(h, g)}).Adj u w := by simp [huw, he]
          rcases hu with hu | hu
          · exact Or.inl (hu.trans hedel.reachable)
          · apply Or.inr
            change (G.deleteEdges {s(g, h)}).Reachable g w
            change (G.deleteEdges {s(g, h)}).Reachable g u at hu
            rw [hswap] at hu ⊢
            exact hu.trans hedel.reachable
    obtain ⟨p⟩ := ht.connected h x
    exact (reach_split (Or.inl (edgeSide_left G h g)) p).resolve_left hx

private lemma skew_sum_on {V : Type*} (f : V → V → ℤ) (hf : ∀ u v, f u v = -f v u) (s : Finset V) :
    ∑ u ∈ s, ∑ v ∈ s, f u v = 0 := by
  have he : (∑ u ∈ s, ∑ v ∈ s, f u v) = -(∑ u ∈ s, ∑ v ∈ s, f u v) := by
    calc
      _ = ∑ u ∈ s, ∑ v ∈ s, -f v u := by
        apply sum_congr rfl
        intro u _
        exact sum_congr rfl fun v _ => hf u v
      _ = -(∑ u ∈ s, ∑ v ∈ s, f v u) := by simp only [sum_neg_distrib]
      _ = _ := by congr 1; rw [sum_comm]
  omega

private lemma side_level_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (a : Orientation G) (ht : G.IsAcyclic) {h g : V} (hhg : G.Adj h g)
    [DecidablePred (· ∈ edgeSide G h g)] :
    (∑ x ∈ univ.filter (· ∈ edgeSide G h g), a.level x) = a.val h g := by
  classical
  let S := univ.filter (· ∈ edgeSide G h g)
  have hh : h ∈ S := by simp [S, edgeSide_left G h g]
  have hg : g ∈ Sᶜ := by simp [S, edgeSide_right ht hhg]
  have hsplit (u : V) : a.level u = (∑ v ∈ S, a.val u v) + ∑ v ∈ Sᶜ, a.val u v :=
    (sum_add_sum_compl S _).symm
  change (∑ x ∈ S, a.level x) = _
  simp_rw [hsplit, sum_add_distrib]
  rw [skew_sum_on a.val a.skew, zero_add]
  have cross (u v : V) (hu : u ∈ S) (hv : v ∈ Sᶜ) :
      a.val u v = if u = h ∧ v = g then a.val h g else 0 := by
    have hus : u ∈ edgeSide G h g := (mem_filter.mp hu).2
    have hvs : v ∉ edgeSide G h g := by simpa [S] using hv
    by_cases huv : G.Adj u v
    · have he := edgeSide_neighbors ht hhg hus huv
      have he' := he.resolve_left hvs
      obtain ⟨rfl, rfl⟩ := he'
      simp
    · have he : ¬(u = h ∧ v = g) := by rintro ⟨rfl, rfl⟩; exact huv hhg
      simp [a.nonedge u v huv, he]
  calc
    _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, if u = h ∧ v = g then a.val h g else 0 := by
      apply sum_congr rfl
      intro u hu
      exact sum_congr rfl fun v hv => cross u v hu hv
    _ = a.val h g := by
      simp only [ite_and, sum_ite_irrel]
      simp [hh, hg]

private noncomputable def Orientation.flipSide {V : Type*} {G : SimpleGraph V}
    (a : Orientation G) (h g : V) : Orientation G := by
  classical
  exact {
    val := fun u v => if u ∈ edgeSide G h g ∧ v ∈ edgeSide G h g then -a.val u v else a.val u v
    skew := by
      intro u v
      by_cases hu : u ∈ edgeSide G h g <;> by_cases hv : v ∈ edgeSide G h g <;>
        simp [hu, hv, a.skew u v]
    edge := by
      intro u v huv
      rcases a.edge u v huv with he | he <;> split_ifs <;> simp [he]
    nonedge := by intro u v huv; simp [a.nonedge u v huv] }

private lemma Orientation.flipSide_out {V : Type*} [Fintype V] {G : SimpleGraph V} (a : Orientation G) {h g x : V}
    (hx : x ∉ edgeSide G h g) : (a.flipSide h g).level x = a.level x := by
  classical
  unfold Orientation.level
  apply sum_congr rfl
  intro y _
  simp [Orientation.flipSide, hx]

private lemma Orientation.flipSide_in {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (a : Orientation G) (ht : G.IsAcyclic)
    {h g x : V} (hhg : G.Adj h g) (hx : x ∈ edgeSide G h g) :
    (a.flipSide h g).level x = -a.level x + if x = h then 2 * a.val h g else 0 := by
  classical
  have hp (y : V) : (a.flipSide h g).val x y = -a.val x y +
      if x = h ∧ y = g then 2 * a.val h g else 0 := by
    by_cases hy : y ∈ edgeSide G h g
    · have hnot : ¬(x = h ∧ y = g) := by
        rintro ⟨_, rfl⟩
        exact edgeSide_right ht hhg hy
      simp [Orientation.flipSide, hx, hy, hnot]
    · by_cases hadj : G.Adj x y
      · obtain ⟨rfl, rfl⟩ := (edgeSide_neighbors ht hhg hx hadj).resolve_left hy
        simp [Orientation.flipSide, edgeSide_right ht hhg]
        ring
      · have hn : ¬(x = h ∧ y = g) := by rintro ⟨rfl, rfl⟩; exact hadj hhg
        simp [Orientation.flipSide, hy, a.nonedge x y hadj, hn]
  unfold Orientation.level
  simp_rw [hp, sum_add_distrib, sum_neg_distrib, ite_and, sum_ite_irrel]
  simp

private lemma side_decompose {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {h g : V} [DecidablePred (· ∈ edgeSide G h g)]
    (f : V → ℤ) :
    (∑ x : edgeSide G h g, f x.val) =
      f h + ∑ x ∈ (univ.filter (· ∈ edgeSide G h g)).erase h, f x := by
  rw [← sum_subtype (univ.filter (· ∈ edgeSide G h g)) (by intro x; simp)]
  exact (add_sum_erase _ _ (by simp [edgeSide_left G h g])).symm

private lemma side_partitions {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ht : G.IsTree) {h g : V} (hhg : G.Adj h g)
    [DecidablePred (· ∈ edgeSide G h g)] [DecidablePred (· ∈ edgeSide G g h)] (f : V → ℤ) :
    ∑ x, f x = f h + f g +
      (∑ x ∈ (univ.filter (· ∈ edgeSide G h g)).erase h, f x) +
      ∑ x ∈ (univ.filter (· ∈ edgeSide G g h)).erase g, f x := by
  have hc : (univ.filter (· ∈ edgeSide G h g))ᶜ = (univ.filter (· ∈ edgeSide G g h)) := by
    ext x
    simp [edgeSide_complement ht hhg]
  have hh : h ∈ univ.filter (· ∈ edgeSide G h g) := by simp [edgeSide_left G h g]
  have hg : g ∈ univ.filter (· ∈ edgeSide G g h) := by simp [edgeSide_left G g h]
  rw [← sum_add_sum_compl (univ.filter (· ∈ edgeSide G h g)) f, hc,
    ← add_sum_erase _ _ hh, ← add_sum_erase _ _ hg]
  ring

private lemma positive_hub_saturated {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : Orientation G} (ha : a.IsMaximum) (ht : G.IsTree)
    {h g : V} (hubs : ∀ x, 3 ≤ G.degree x ↔ x = h ∨ x = g)
    (hpos : 0 < a.level h) : a.level h = G.degree h := by
  classical
  by_contra hneq
  obtain ⟨hadj, hval, hlh, hlg, hdegrees⟩ := positive_mixed_configuration ha hubs hpos hneq
  let s := (univ.filter (· ∈ edgeSide G h g)).erase h
  let t := (univ.filter (· ∈ edgeSide G g h)).erase g
  let b := a.flipSide h g
  have hdegree : (3 : ℤ) ≤ G.degree h := by
    exact_mod_cast (hubs h).mpr (Or.inl rfl)
  have hsumS : (∑ x ∈ s, a.level x) = 1 - (G.degree h : ℤ) := by
    have hh := side_level_sum a ht.isAcyclic hadj
    have he := add_sum_erase (a := h) (univ.filter (· ∈ edgeSide G h g)) a.level
      (by simp [edgeSide_left G h g])
    rw [hval] at hh
    change a.level h + ∑ x ∈ s, a.level x = _ at he
    omega
  have hsumT : (∑ x ∈ t, a.level x) = 1 - (G.degree g : ℤ) := by
    have hh := side_level_sum a ht.isAcyclic hadj.symm
    have he := add_sum_erase (a := g) (univ.filter (· ∈ edgeSide G g h)) a.level
      (by simp [edgeSide_left G g h])
    have hv : a.val g h = 1 := by have := a.skew h g; omega
    rw [hv] at hh
    change a.level g + ∑ x ∈ t, a.level x = _ at he
    omega
  have hlowS : ∀ x ∈ s, smallLevel (a.level x) ∧ |a.level x| = G.degree x := by
    intro x hx
    have hxh := (mem_erase.mp hx).1
    have hxs := (mem_filter.mp (mem_erase.mp hx).2).2
    have hxg : x ≠ g := fun he => edgeSide_right ht.isAcyclic hadj (he ▸ hxs)
    have hh := low_levels ha ht hadj hubs hxh hxg
    exact ⟨by rcases hh.1 with he | he | he | he <;> simp [smallLevel, he], hh.2⟩
  have hlowT : ∀ x ∈ t, smallLevel (a.level x) ∧ |a.level x| = G.degree x := by
    intro x hx
    have hxg := (mem_erase.mp hx).1
    have hxs := (mem_filter.mp (mem_erase.mp hx).2).2
    have hxh : x ≠ h := fun he => edgeSide_right ht.isAcyclic hadj.symm (he ▸ hxs)
    have hh := low_levels ha ht hadj hubs hxh hxg
    exact ⟨by rcases hh.1 with he | he | he | he <;> simp [smallLevel, he], hh.2⟩
  have hbalS : (∑ x ∈ s, a.level x) = ∑ x ∈ s, (|a.level x| - 2) := by
    have hh := side_excess ht hadj
    rw [side_decompose (fun x => (G.degree x : ℤ) - 2)] at hh
    have he : (∑ x ∈ s, (|a.level x| - 2)) = ∑ x ∈ s, ((G.degree x : ℤ) - 2) := by
      exact sum_congr rfl fun x hx => congrArg (· - 2) (hlowS x hx).2
    rw [he, hsumS]
    change (G.degree h : ℤ) - 2 + ∑ x ∈ s, ((G.degree x : ℤ) - 2) = -1 at hh
    omega
  have hbalT : (∑ x ∈ t, a.level x) = ∑ x ∈ t, (|a.level x| - 2) := by
    have hh := side_excess ht hadj.symm
    rw [side_decompose (fun x => (G.degree x : ℤ) - 2)] at hh
    have he : (∑ x ∈ t, (|a.level x| - 2)) = ∑ x ∈ t, ((G.degree x : ℤ) - 2) := by
      exact sum_congr rfl fun x hx => congrArg (· - 2) (hlowT x hx).2
    rw [he, hsumT]
    change (G.degree g : ℤ) - 2 + ∑ x ∈ t, ((G.degree x : ℤ) - 2) = -1 at hh
    omega
  have hbh : b.level h = -(G.degree h : ℤ) := by
    rw [Orientation.flipSide_in a ht.isAcyclic hadj (edgeSide_left G h g)]
    simp [hlh, hval]
    ring
  have hbg : b.level g = G.degree g := by
    rw [Orientation.flipSide_out a (edgeSide_right ht.isAcyclic hadj), hlg]
  have hbs : ∀ x ∈ s, smallLevel (a.level x) ∧ b.level x = -a.level x := by
    intro x hx
    refine ⟨(hlowS x hx).1, ?_⟩
    rw [Orientation.flipSide_in a ht.isAcyclic hadj (mem_filter.mp (mem_erase.mp hx).2).2]
    simp [(mem_erase.mp hx).1]
  have hbt : ∀ x ∈ t, smallLevel (a.level x) ∧ b.level x = a.level x := by
    intro x hx
    refine ⟨(hlowT x hx).1, ?_⟩
    exact a.flipSide_out ((edgeSide_complement ht hadj x).mp (mem_filter.mp (mem_erase.mp hx).2).2)
  have he := energy_side_strict a.level b.level s t h g (G.degree h) (G.degree g)
    (side_partitions ht hadj) hdegree (by exact_mod_cast hdegrees) hlh hlg hbh hbg hbs hbt
    hsumS hsumT hbalS hbalT
  have := ha b
  omega

private lemma hub_saturated {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : Orientation G} (ha : a.IsMaximum) (ht : G.IsTree)
    {h g : V} (hubs : ∀ x, 3 ≤ G.degree x ↔ x = h ∨ x = g) :
    |a.level h| = G.degree h := by
  classical
  have hz : a.level h ≠ 0 := by
    intro hh
    exact zero_not_hub ha ht.isAcyclic hubs hh ((hubs h).mpr (Or.inl rfl))
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hh := positive_hub_saturated ha.neg ht hubs
      (show 0 < a.neg.level h by rw [a.neg_level]; omega)
    rw [a.neg_level] at hh
    rw [abs_of_nonpos hneg.le, hh]
  · rw [abs_of_nonneg hpos.le, positive_hub_saturated ha ht hubs hpos]

private lemma ofArrangement_level {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin n) (u : V) :
    (ofArrangement G π).level u = linearArrangementLevel G π u := by
  have he (v : V) : (ofArrangement G π).val u v =
      (if G.Adj u v ∧ π u < π v then 1 else 0) -
        (if G.Adj u v ∧ π v < π u then 1 else 0) := by
    by_cases ha : G.Adj u v
    · rcases lt_trichotomy (π u) (π v) with hh | hh | hh
      · simp [ofArrangement, rankSign, ha, hh, not_lt_of_ge hh.le]
      · simp [ofArrangement, rankSign, ha, hh]
      · simp [ofArrangement, rankSign, ha, hh, not_lt_of_ge hh.le]
    · simp [ofArrangement, ha]
  unfold Orientation.level linearArrangementLevel
  simp_rw [he, sum_sub_distrib, sum_boole]

private lemma thistle_strict {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin n) {u : V} (hu : IsThistle G π u) :
    |(ofArrangement G π).level u| < G.degree u := by
  rw [ofArrangement_level]
  exact hu

private lemma mixed_level_zero {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : Orientation G} (ha : a.IsMaximum) (ht : G.IsTree)
    {h g : V} (hubs : ∀ x, 3 ≤ G.degree x ↔ x = h ∨ x = g)
    {u : V} (hu : |a.level u| < G.degree u) : a.level u = 0 := by
  classical
  have hsh := hub_saturated ha ht hubs
  have hsg := hub_saturated ha ht (h := g) (g := h) (fun x => (hubs x).trans or_comm)
  have huh : u ≠ h := by intro he; subst u; omega
  have hug : u ≠ g := by intro he; subst u; omega
  have hpos : 0 < G.degree u := (ht.connected u h).degree_pos_left huh
  have hle : ¬3 ≤ G.degree u := fun hd => ((hubs u).mp hd).elim huh hug
  have hd : G.degree u = 1 ∨ G.degree u = 2 := by omega
  rcases hd with hd | hd
  · have hh := a.level_leaf hd
    rw [hh, hd] at hu
    omega
  · have hh := a.level_degree_two hd
    rw [hd] at hu
    rcases hh with hh | hh | hh
    · simp [hh] at hu
    · exact hh
    · simp [hh] at hu

end ArrangementProof

/-- The cost of an arrangement is the negative sum of positions weighted by vertex levels. -/
public theorem linearArrangementCost_eq_neg_sum {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ≃ Fin n) :
    G.linearArrangementCost π = -(∑ v, (π v : ℤ) * G.linearArrangementLevel π v) := by
  have h := (ArrangementProof.ofArrangement G π).score_eq π
  rw [ArrangementProof.score_ofArrangement, ArrangementProof.doubleCost_eq] at h
  simp_rw [ArrangementProof.ofArrangement_level] at h
  omega

/-- The absolute level of a vertex is bounded by its degree. -/
public theorem abs_linearArrangementLevel_le_degree {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V ≃ Fin n) (v : V) :
    |G.linearArrangementLevel π v| ≤ G.degree v := by
  rw [← ArrangementProof.ofArrangement_level]
  exact abs_le.mpr ((ArrangementProof.ofArrangement G π).level_bounds v)

/-- A vertex lies in the hub bridge precisely when it is distinct from both hubs
and belongs to the support of a path between them. -/
public theorem inHubBridge_iff {V : Type*} {G : SimpleGraph V} {h g v : V} :
    G.InHubBridge h g v ↔ v ≠ h ∧ v ≠ g ∧ ∃ p : G.Walk h g, p.IsPath ∧ v ∈ p.support :=
  Iff.rfl

/-- A vertex is a thistle precisely when its absolute level is strictly less than its degree. -/
public theorem isThistle_iff {V : Type*} [Fintype V] {n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V ≃ Fin n} {v : V} :
    G.IsThistle π v ↔ |G.linearArrangementLevel π v| < (G.degree v : ℤ) :=
  Iff.rfl

/-- If every vertex of degree at least three in a tree is one of the designated hubs, and both
designated hubs have degree at least three, a maximum linear arrangement has at most one thistle.
Any thistle is internal to the path between the designated hubs. -/
public theorem IsTree.thistles_of_maximum_linearArrangement {V : Type*} [Fintype V] {n : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (htree : G.IsTree) {h g : V}
    (hubs : ∀ v, 3 ≤ G.degree v ↔ v = h ∨ v = g)
    (π : V ≃ Fin n) (hmaximum : ∀ σ : V ≃ Fin n, G.linearArrangementCost σ ≤ G.linearArrangementCost π) :
    (∀ u v, G.IsThistle π u → G.IsThistle π v → u = v) ∧
      ∀ v, G.IsThistle π v → G.InHubBridge h g v := by
  classical
  have ha := ArrangementProof.maximum_orientation G π hmaximum
  have hzero (v : V) (hv : G.IsThistle π v) :
      (ArrangementProof.ofArrangement G π).level v = 0 :=
    ArrangementProof.mixed_level_zero ha htree hubs (ArrangementProof.thistle_strict G π hv)
  constructor
  · intro u v hu hv
    exact ArrangementProof.zero_unique ha htree hubs (hzero u hu) (hzero v hv)
  · intro v hv
    exact ArrangementProof.zero_bridge ha htree hubs (hzero v hv)

end SimpleGraph
