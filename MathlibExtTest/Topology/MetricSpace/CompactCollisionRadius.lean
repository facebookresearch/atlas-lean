/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.CompactCollisionRadius
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Closest pairs, independent budgets, and failure of the half-gap rule on a discrete space -/

open Set Metric TopologicalSpace

namespace CompactCollisionRadiusTest

-- Lebl I v6.3, §7.5, Ex. 7.5.10(a,b), p. 294: pointwise and joint continuity. The max formula
-- checks that the product carries the particular metric requested by the reference to 7.1.6(b).
example {X : Type*} [MetricSpace X] (p : X) : Continuous (fun x ↦ dist x p) ∧
    Continuous (fun q : X × X ↦ dist q.1 q.2) ∧ ∀ a b : X × X,
      dist a b = max (dist a.1 b.1) (dist a.2 b.2) :=
  ⟨continuous_id.dist continuous_const, continuous_dist, fun _ _ ↦ Prod.dist_eq⟩

-- Part (c): nonemptiness is necessary to select points of the two compact sets.
example {X : Type*} [MetricSpace X] {A B : Set X} (ha : IsCompact A) (hb : IsCompact B)
    (hna : A.Nonempty) (hnb : B.Nonempty) : ∃ a ∈ A, ∃ b ∈ B,
      dist a b = sInf ((fun p : X × X ↦ dist p.1 p.2) '' (A ×ˢ B)) := by
  obtain ⟨g, hg⟩ := ((ha.prod hb).image continuous_dist).exists_isLeast
    ((hna.prod hnb).image _)
  obtain ⟨p, hp, hpg⟩ := hg.1
  exact ⟨p.1, hp.1, p.2, hp.2, hpg.trans hg.csInf_eq.symm⟩

private def A : NonemptyCompacts ℝ := ⟨⟨Icc 0 2, isCompact_Icc⟩, nonempty_Icc.mpr (by norm_num)⟩
private def B : NonemptyCompacts ℝ := ⟨⟨Icc 6 9, isCompact_Icc⟩, nonempty_Icc.mpr (by norm_num)⟩

private theorem gap_eq : sInf ((fun p : ℝ × ℝ ↦ dist p.1 p.2) '' ((A : Set ℝ) ×ˢ (B : Set ℝ))) =
    4 := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨(2, 6), ⟨by norm_num [A], by norm_num [B]⟩, by norm_num [Real.dist_eq]⟩
  · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    change a ∈ Icc (0 : ℝ) 2 at ha
    change b ∈ Icc (6 : ℝ) 9 at hb
    change 4 ≤ |a - b|
    exact (show 4 ≤ -(a-b) by linarith [ha.2, hb.1]).trans (neg_le_abs _)

private abbrev meet (r s : ℝ) := ∃ A' B' : NonemptyCompacts ℝ,
  dist A A' ≤ r ∧ dist B B' ≤ s ∧ ((A' : Set ℝ) ∩ (B' : Set ℝ)).Nonempty

-- A nonsymmetric allocation works at equality, one fixed side can work, and falling short fails.
example : meet 1 3 ∧ meet 0 4 ∧ ¬ meet 1 2 := by
  have h (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) : meet r s ↔ 4 ≤ r + s := by
    rw [meet, exists_intersecting_compact_perturbations_iff A B hr hs, gap_eq]
  exact ⟨(h 1 3 (by norm_num) (by norm_num)).mpr (by norm_num),
    (h 0 4 (by norm_num) (by norm_num)).mpr (by norm_num),
    fun H ↦ (by norm_num : ¬ (4 : ℝ) ≤ 1 + 2) ((h _ _ (by norm_num) (by norm_num)).mp H)⟩

-- Not just an infimum: the least max-displacement for this pair is attained at two.
example : IsLeast ((fun p : NonemptyCompacts ℝ × NonemptyCompacts ℝ ↦ dist (A,B) p) ''
    {p | ((p.1 : Set ℝ) ∩ (p.2 : Set ℝ)).Nonempty}) 2 := by
  have H := isLeast_dist_to_intersecting_compact_pairs A B
  rw [gap_eq] at H
  norm_num at H
  exact H

-- An infinite family can be made to contain zero precisely at the stated individual budgets.
example : let K (n : ℕ) := ({(n : ℝ)} : NonemptyCompacts ℝ)
          ∃ L : ℕ → NonemptyCompacts ℝ, ∀ n, (0 : ℝ) ∈ L n ∧ dist (K n) (L n) ≤ n := by
  apply (exists_compact_perturbations_containing_iff _ _ _).mpr
  intro n
  change infDist (0 : ℝ) {(n : ℝ)} ≤ n
  simp [infDist_singleton, Real.dist_eq]

-- In the natural-number metric, even a budget of 1/2 on each side does not allow the two
-- adjacent singleton sets to meet. A midpoint cannot be supplied by this ambient space.
example : let K (i : Bool) := ({if i then (1 : ℕ) else 0} : NonemptyCompacts ℕ)
          ¬ ∃ (z : ℕ) (L : Bool → NonemptyCompacts ℕ), ∀ i, z ∈ L i ∧ dist (K i) (L i) ≤ 1 / 2 := by
  dsimp only
  rintro ⟨z, L, h⟩
  have hi := (exists_compact_perturbations_containing_iff _ _ z).mp ⟨L, h⟩
  have h0 := hi false
  have h1 := hi true
  change infDist z {(0 : ℕ)} ≤ (1 / 2 : ℝ) at h0
  change infDist z {(1 : ℕ)} ≤ (1 / 2 : ℝ) at h1
  rw [infDist_singleton] at h0 h1
  have hz : z = 0 := by
    by_contra hn
    linarith [Nat.pairwise_one_le_dist hn]
  subst z
  norm_num [Nat.dist_eq] at h1

end CompactCollisionRadiusTest
