/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Metric
public import Mathlib.Data.Finset.Prod

/-!
# Distances from ordered labels

An injective labeling of a finite subset of a metric space by linearly ordered indices lets us
enumerate distances and count their multiplicities using just the increasing pairs of labels.
-/

namespace Finset

variable {ι X : Type*} [LinearOrder ι] [MetricSpace X]

open Classical in
/-- **Distance set from increasing pairs.** For a finite set of labels in a linear order and an
embedding into a metric space, every distance between distinct images comes from an increasing
pair of labels, and every such pair gives a distance in the set. -/
public theorem distanceSet_map_eq_image_filter_lt (s : Finset ι) (p : ι ↪ X) :
    distanceSet (s.map p) = ((s ×ˢ s).filter fun ij ↦ ij.1 < ij.2).image
      (fun ij ↦ dist (p ij.1) (p ij.2)) := by
  ext d
  simp only [distanceSet, mem_image, mem_offDiag, mem_map, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, hne⟩, rfl⟩
    rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg p h)) with hij | hji
    · exact ⟨(i, j), ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    · exact ⟨(j, i), ⟨⟨hj, hi⟩, hji⟩, dist_comm _ _⟩
  · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    exact ⟨(p i, p j), ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, fun h ↦ hij.ne (p.injective h)⟩, rfl⟩

open Classical in
/-- **Distance multiplicity from increasing pairs.** For a finite set of labels in a linear order
and an embedding into a metric space, the unordered-pair multiplicity of a real distance is exactly
the number of increasing label pairs whose images are at that distance. -/
public theorem distanceMultiplicity_map_eq_card_filter_lt (s : Finset ι) (p : ι ↪ X) (d : ℝ) :
    distanceMultiplicity (s.map p) d =
      ((s ×ˢ s).filter fun ij ↦ ij.1 < ij.2 ∧ dist (p ij.1) (p ij.2) = d).card := by
  let P := (s ×ˢ s).filter fun ij ↦ ij.1 < ij.2 ∧ dist (p ij.1) (p ij.2) = d
  let Q := (s ×ˢ s).filter fun ij ↦ ij.2 < ij.1 ∧ dist (p ij.1) (p ij.2) = d
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro ij hp hq
    exact (mem_filter.mp hp).2.1.asymm (mem_filter.mp hq).2.1
  have hswap : P.card = Q.card := by
    refine card_equiv (Equiv.prodComm _ _) ?_
    intro ij
    simp [P, Q, dist_comm (p ij.1) (p ij.2), and_comm]
  have hord : ((s.map p).offDiag.filter fun xy ↦ dist xy.1 xy.2 = d) =
      (P ∪ Q).map (p.prodMap p) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_offDiag, mem_map, mem_union, P, Q, mem_product]
    constructor
    · rintro ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, hne⟩, hd⟩
      refine ⟨(i, j), ?_, rfl⟩
      rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg p h)) with hij | hji
      · exact Or.inl ⟨⟨hi, hj⟩, hij, hd⟩
      · exact Or.inr ⟨⟨hi, hj⟩, hji, hd⟩
    · rintro ⟨⟨i, j⟩, hij, hxy⟩
      obtain rfl : p i = x := congrArg Prod.fst hxy
      obtain rfl : p j = y := congrArg Prod.snd hxy
      rcases hij with ⟨⟨hi, hj⟩, hij, hd⟩ | ⟨⟨hi, hj⟩, hji, hd⟩
      · exact ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, fun h ↦ hij.ne (p.injective h)⟩, hd⟩
      · exact ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, fun h ↦ hji.ne (p.injective h).symm⟩, hd⟩
  rw [distanceMultiplicity, hord, card_map, card_union_of_disjoint hdisj, ← hswap]
  change (P.card + P.card) / 2 = P.card
  omega

end Finset
