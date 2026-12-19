/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Connected.IntersectionGraphComponents
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! # Common points, endpoint overlaps, and the need for local finiteness -/

open Set Topology Filter SimpleGraph

namespace IntersectionGraphComponentsTest

-- Lebl I v6.3, §7.2, Exercise 7.2.10, p. 272. Neither local finiteness nor closedness
-- is required when the whole family shares a point.
example {X : Type*} [MetricSpace X] (S : ℕ → Set X) (hs : ∀ n, IsConnected (S n))
    (x : X) (hx : ∀ n, x ∈ S n) : IsConnected (⋃ n, S n) :=
  ⟨⟨x, mem_iUnion_of_mem 0 (hx 0)⟩, isPreconnected_iUnion ⟨x, mem_iInter.mpr hx⟩
    (fun n ↦ (hs n).isPreconnected)⟩

-- A chain of three closed intervals: reaching the third piece genuinely requires two edges.
example : let S (i : Fin 3) := Icc ((i.val : ℕ) : ℝ) ((i.val : ℝ) + 1)
          (3 : ℝ) ∈ connectedComponentIn (⋃ i, S i) 0 ∧ (S 0 ∩ S 2) = ∅ := by
  let S (i : Fin 3) := Icc (i.val : ℝ) ((i.val : ℝ) + 1)
  have h01 : (intersectionGraph S).Adj 0 1 := intersectionGraph_adj.mpr
    ⟨by decide, 1, by norm_num [S], by norm_num [S]⟩
  have h12 : (intersectionGraph S).Adj 1 2 := intersectionGraph_adj.mpr
    ⟨by decide, 2, by norm_num [S], by norm_num [S]⟩
  constructor
  · rw [connectedComponentIn_iUnion_eq_reachable_union (locallyFinite_of_finite S)
      (fun _ ↦ isClosed_Icc) (fun _ ↦ isPreconnected_Icc) (show (0 : ℝ) ∈ S 0 by norm_num [S])]
    exact mem_iUnion_of_mem ⟨2, h01.reachable.trans h12.reachable⟩ (by norm_num [S])
  · apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨h, h'⟩
    have h1 : x ≤ 1 := by simpa [S] using h.2
    have h2 : 2 ≤ x := by simpa [S] using h'.1
    linarith

private noncomputable def intervals : Option ℕ → Set ℝ
  | none => {0}
  | some n => Icc (1 / ((n : ℝ) + 1)) 1

private theorem interval_union : ⋃ i, intervals i = Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hx⟩
    cases i with
    | none => rw [show x = 0 from hx]; norm_num
    | some n => exact ⟨(by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)).trans hx.1, hx.2⟩
  · intro hx
    rcases hx.1.eq_or_lt with he | hp
    · exact mem_iUnion_of_mem none he.symm
    · obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.eventually
        (eventually_lt_nhds hp)).exists
      exact mem_iUnion_of_mem (some n) ⟨hn.le, hx.2⟩

-- Countably many closed connected pieces whose union is connected, but with an isolated
-- vertex in their graph. The family cannot be locally finite at zero.
example : (∀ i, IsClosed (intervals i) ∧ IsConnected (intervals i)) ∧
    IsConnected (⋃ i, intervals i) ∧ ¬ (intersectionGraph intervals).Connected ∧
      ¬ _root_.LocallyFinite intervals := by
  have hall (i) : IsClosed (intervals i) ∧ IsConnected (intervals i) := by
    cases i with
    | none => exact ⟨isClosed_singleton, isConnected_singleton⟩
    | some n => exact ⟨isClosed_Icc, isConnected_Icc ((div_le_one (by positivity)).mpr (by simp))⟩
  have hU : IsConnected (⋃ i, intervals i) := interval_union ▸ isConnected_Icc zero_le_one
  have hnone : (intersectionGraph intervals).neighborSet none = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hne, z, hz, hz'⟩ := intersectionGraph_adj.mp hj
    cases j with
    | none => exact hne rfl
    | some n =>
      have hzero : z = 0 := hz
      have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      exact hpos.not_ge (hz'.1.trans_eq hzero)
  have hbad : ¬ (intersectionGraph intervals).Connected := fun hg ↦
    not_reachable_of_neighborSet_left_eq_empty (by decide : none ≠ some 0) hnone
      (hg.preconnected none (some 0))
  exact ⟨hall, hU, hbad, fun hl ↦ hbad ((isConnected_iUnion_iff_intersectionGraph_connected hl
    (fun i ↦ (hall i).1) (fun i ↦ (hall i).2)).mp hU)⟩

-- An empty index family has neither a connected graph nor a connected union.
example : ¬ (intersectionGraph (fun _ : Empty ↦ (univ : Set ℝ))).Connected := by
  rw [← isConnected_iUnion_iff_intersectionGraph_connected (locallyFinite_of_finite _)
    (fun i ↦ nomatch i) (fun i ↦ nomatch i)]
  simp only [iUnion_of_empty]
  exact fun h ↦ h.nonempty.ne_empty rfl

-- With just two pieces, closedness cannot be dropped: the origin and the open positive ray
-- are disjoint, even though their union is the connected closed positive ray.
example : ∃ S : Bool → Set ℝ, _root_.LocallyFinite S ∧ (∀ i, IsConnected (S i)) ∧
    IsConnected (⋃ i, S i) ∧ ¬ (intersectionGraph S).Connected := by
  let S (i : Bool) : Set ℝ := if i then Ioi 0 else {0}
  refine ⟨S, locallyFinite_of_finite _, ?_, ?_, ?_⟩
  · intro i; cases i <;> simp [S, isConnected_singleton, isConnected_Ioi]
  · have he : (⋃ i, S i) = Ici 0 := by
      ext x
      simp only [mem_iUnion, Bool.exists_bool, S, Bool.false_eq_true, ↓reduceIte, mem_singleton_iff,
        mem_Ioi, mem_Ici]
      constructor
      · rintro (rfl | hx); exact le_rfl; exact hx.le
      · exact fun hx ↦ hx.eq_or_lt.imp Eq.symm id
    rw [he]; exact isConnected_Ici
  · intro h
    have h0 : (intersectionGraph S).neighborSet false = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hne, x, hx, hx'⟩ := intersectionGraph_adj.mp hj
      cases j with
      | false => exact hne rfl
      | true => exact (show 0 < x from hx').ne' (show x = 0 from hx)
    exact not_reachable_of_neighborSet_left_eq_empty Bool.false_ne_true h0 (h.preconnected _ _)

end IntersectionGraphComponentsTest
