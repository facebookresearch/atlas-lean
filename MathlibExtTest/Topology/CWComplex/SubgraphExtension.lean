/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.CWComplex.SubgraphExtension
import Mathlib.Analysis.Normed.Module.Connected

open Set Topology Topology.CWComplex
noncomputable section
namespace SubgraphExtensionTest

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

-- Use precisely the frontier of an actual one-cell, not a chosen pair of isolated abstract points.
private theorem frontier_subgraph (e : cell C 1) : ∃ A : Subcomplex C,
    (A : Set X) = cellFrontier 1 e := by
  obtain ⟨u, v, huv⟩ := exists_cellFrontier_one_eq e
  let cells : ∀ n, Set (cell C n) | 0 => {u, v} | _ + 1 => ∅
  refine ⟨Subcomplex.mk' C (cellFrontier 1 e) cells ?_ ?_, rfl⟩
  · intro n i; cases n with
    | zero => rcases i with ⟨i, hi⟩; rcases (hi : i = u ∨ i = v) with rfl | rfl <;>
        rw [huv] <;> first | exact subset_union_left | exact subset_union_right
    | succ n => exact i.2.elim
  · rw [huv, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton]
    ext x; simp only [mem_iUnion, mem_union, mem_singleton_iff]; constructor
    · rintro ⟨n, i, hx⟩; cases n with
      | zero => rcases i with ⟨i, hi⟩; rcases (hi : i = u ∨ i = v) with rfl | rfl <;>
          simp_all [openCell_zero_eq_singleton]
      | succ n => exact i.property.elim
    · rintro (rfl | rfl)
      · exact ⟨0, ⟨u, Or.inl rfl⟩, by simp [openCell_zero_eq_singleton]⟩
      · exact ⟨0, ⟨v, Or.inr rfl⟩, by simp [openCell_zero_eq_singleton]⟩

-- The two distinct ends cannot retract, although every real-valued map on them extends.
example (hd : ∀ n, IsEmpty (cell C (n + 2))) (e : cell C 1)
    (h : (cellFrontier 1 e).Nontrivial) : ∃ A : Subcomplex C, (A : Set X) = cellFrontier 1 e ∧
      (¬ ∃ r : C(↥C, ↥A), Function.LeftInverse r (inclusion A.subset_complex)) ∧
      ∀ f : C(↥A, ℝ), ∃ F : C(↥C, ℝ), ∀ a : A, F (inclusion A.subset_complex a) = f a := by
  obtain ⟨A, hA⟩ := frontier_subgraph e
  refine ⟨A, hA, ?_, fun f ↦ (Subgraph.extension_iff A hd f).mpr
    (fun a b _ ↦ PathConnectedSpace.joined _ _)⟩
  have fin : (A : Set X).Finite := by
    rw [hA, RelCWComplex.cellFrontier_one_eq, image_pair]; exact (finite_singleton _).insert _
  let _ : DiscreteTopology A := isDiscrete_iff_discreteTopology.mp fin.isDiscrete
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  let a : A := ⟨x, (show x ∈ (A : Set X) by rwa [hA])⟩
  let b : A := ⟨y, (show y ∈ (A : Set X) by rwa [hA])⟩
  have hc : IsPathConnected (closedCell 1 e) :=
    (Metric.isPathConnected_closedBall (by norm_num : (0 : ℝ) ≤ 1)).image'
      (RelCWComplex.continuousOn 1 e)
  have q := (hc.joinedIn _ (cellFrontier_subset_closedCell 1 e hx) _
    (cellFrontier_subset_closedCell 1 e hy)).mono (closedCell_subset_complex 1 e)
  rintro ⟨r, hr⟩
  have j : Joined (inclusion A.subset_complex a) (inclusion A.subset_complex b) := q.joined_subtype
  obtain ⟨p⟩ := (j.map r.continuous)
  exact hxy (congrArg Subtype.val ((hr a).symm.trans (p.source.symm.trans
    ((p.continuous.isConst_of_preconnectedSpace 0 1).trans (p.target.trans (hr b))))))

-- Separate extensions for the two-point target yield a continuous choice of extensions
-- for *every* target, even with its ordinary compact-open topology.
example (A : Subcomplex C) [Nonempty A] (hd : ∀ n, IsEmpty (cell C (n + 2)))
    (colors : ∀ f : C(↥A, Bool), ∃ F : C(↥C, Bool), ∀ a, F (inclusion A.subset_complex a) = f a)
    (Y : Type*) [TopologicalSpace Y] : ∃ S : C(C(↥A, Y), C(↥C, Y)),
      ∀ f a, S f (inclusion A.subset_complex a) = f a := by
  obtain ⟨r, hr⟩ := (Subgraph.colors_iff A hd).mp colors
  exact ⟨⟨fun f ↦ f.comp r, ContinuousMap.continuous_precomp r⟩, fun f a ↦ congrArg f (hr a)⟩

end SubgraphExtensionTest
end
