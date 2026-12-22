/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.TripleIntersectionCover
import Mathlib.Tactic

/-! Tests of the distinguished member and the finite support of loop fillings. -/

open Set TripleIntersectionCover
noncomputable section
namespace TripleIntersectionCoverTest

private def arm (b : Bool) : Set ℝ := if b then Ioo 1 3 else Ioo (-3) (-1)
private abbrev middle := Ioo (-2 : ℝ) 2

-- The two other opens need not even meet one another. Neither is contained in the middle.
example : (arm false ∩ arm true) = ∅ ∧ IsSimplyConnected (middle ∪ ⋃ i, arm i) := by
  have dis : arm false ∩ arm true = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨a, b⟩; exact (not_lt_of_ge (by norm_num : (1 : ℝ) ≥ -1)) (b.1.trans a.2)
  have cv (i : Bool) : Convex ℝ (arm i) := by cases i <;> exact convex_Ioo ..
  have ne (i : Bool) : (middle ∩ arm i).Nonempty := by
    cases i
    · exact ⟨-3/2, by norm_num [arm, middle], by norm_num [arm]⟩
    · exact ⟨3/2, by norm_num [arm, middle], by norm_num [arm]⟩
  refine ⟨dis, anchored_union middle arm isOpen_Ioo (fun i ↦ by cases i <;> exact isOpen_Ioo)
    ?_ ?_ (fun i ↦ ((convex_Ioo ..).inter (cv i)).isPathConnected (ne i)) ?_⟩
  · have := (convex_Ioo (𝕜 := ℝ) (-2 : ℝ) 2).contractibleSpace ⟨0, by norm_num⟩
    exact inferInstanceAs (SimplyConnectedSpace middle)
  · intro i; have := (cv i).contractibleSpace ((ne i).mono inter_subset_right)
    exact inferInstanceAs (SimplyConnectedSpace (arm i))
  · intro i j hij
    have eq : i = j := by
      by_contra! h; cases i <;> cases j <;> simp_all [inter_comm (arm true) (arm false)]
    subst j; rw [inter_self, inter_assoc, inter_self]
    exact ⟨(cv i).isPathConnected (hij.mono inter_subset_left), ne i⟩

private abbrev ray (n : ℕ) := Iio (n : ℝ)

-- No finite family of these rays together with B covers the line, yet any prescribed
-- compact set and a filling of any given loop fit in one finite selection.
example (x : ℝ) (p : Path x x) (K : Set ℝ) (hK : IsCompact K) :
    (∀ s : Finset ℕ, ray 0 ∪ ⋃ i ∈ s, ray i ≠ univ) ∧
    ∃ s : Finset ℕ, K ⊆ ray 0 ∪ ⋃ i ∈ s, ray i ∧
      ∃ H : p.Homotopy (.refl x), ∀ z, H z ∈ ray 0 ∪ ⋃ i ∈ s, ray i := by
  have total : (⋃ i, ray i) = univ := eq_univ_of_forall fun y ↦ by
    obtain ⟨i, hi⟩ := exists_nat_gt y; exact mem_iUnion.mpr ⟨i, hi⟩
  have neg (i : ℕ) : (-1 : ℝ) ∈ ray i := by
    change -1 < (i : ℝ); linarith [Nat.cast_nonneg (α := ℝ) i]
  have sc (i : ℕ) : IsSimplyConnected (ray i) := by
    have := (convex_Iio (𝕜 := ℝ) (i : ℝ)).contractibleSpace ⟨-1, neg i⟩
    exact inferInstanceAs (SimplyConnectedSpace (ray i))
  have pc (i j : ℕ) := ((convex_Iio (𝕜 := ℝ) (i : ℝ)).inter (convex_Iio (j : ℝ))).isPathConnected
    (show (ray i ∩ ray j).Nonempty from ⟨-1, neg _, neg _⟩)
  refine ⟨?_, finite_filling (ray 0) ray isOpen_Iio (fun _ ↦ isOpen_Iio) (sc 0) sc (pc 0)
    (fun i j _ ↦ ⟨pc i j, -1, ⟨neg _, neg _⟩, neg _⟩) p (by simp [total]) K hK (by simp [total])⟩
  intro s eq
  let n := s.sup id
  have h : (n : ℝ) ∈ ray 0 ∪ ⋃ i ∈ s, ray i := eq ▸ mem_univ _
  rcases h with left | right
  · change (n : ℝ) < (↑(0 : ℕ) : ℝ) at left
    exact (not_lt_of_ge (Nat.cast_nonneg (α := ℝ) n)) (by simpa only [Nat.cast_zero] using left)
  · obtain ⟨i, hi, e⟩ := mem_iUnion₂.mp right
    exact (not_lt_of_ge (Nat.cast_le.mpr (Finset.le_sup (f := id) hi))) e

end TripleIntersectionCoverTest
