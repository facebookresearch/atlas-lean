/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.SkeletalQuotient

/-!
# Tests for the quotient of successive CW skeleta
-/

open Set Metric Topology Topology.CWComplex Topology.CWComplex.SkeletalQuotient

namespace MathlibExtTest.SkeletalQuotient

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

-- A representative-level check across distinct 1-cells: their boundary points have the same
-- image in the skeletal quotient, but their centers remain distinct.
example (i j : cell C 1) (hij : i ≠ j) :
    let D := ↥(closedBall (0 : Fin 1 → ℝ) 1)
    let b : D := ⟨fun _ ↦ 1, by simp⟩
    let o : D := ⟨0, by simp⟩
    let q : (skeleton C 1 : Set X) → SuccQuotient C 0 := Quotient.mk _
    q (diskMap C i b) = q (diskMap C j b) ∧ q (diskMap C i o) ≠ q (diskMap C j o) := by
  intro D b o q
  have : Nonempty (cell C (0 + 1)) := ⟨i⟩
  have hC : C.Nonempty := ⟨_, openCell_subset_complex 1 i (map_zero_mem_openCell 1 i)⟩
  obtain ⟨e, h⟩ := (skeletal_quotient_wedge C hC 0).1 inferInstance
  have hb : b.val ∈ sphere (0 : Fin 1 → ℝ) 1 := by simp [b]
  constructor
  · exact ((h i b).symm.trans (congrArg e (Quotient.sound (Or.inr ⟨hb, hb⟩)))).trans (h j b)
  · intro he
    have he' := Quotient.exact (e.injective ((h i o).trans (he.trans (h j o).symm)))
    rcases he' with heq | ⟨ho, _⟩
    · exact hij (congrArg Sigma.fst heq)
    · change (0 : Fin 1 → ℝ) ∈ sphere 0 1 at ho
      simp at ho

-- Discrete ℕ has infinitely many vertices and no 1-cells. Collapsing the 0-skeleton leaves
-- a single point, unlike the quotient of an empty disjoint union of disks.
example : Nonempty (SuccQuotient (univ : Set ℕ) 0 ≃ₜ Unit) := by
  let : IsEmpty (cell (univ : Set ℕ) (0 + 1)) := inferInstanceAs (IsEmpty PEmpty)
  exact ((skeletal_quotient_wedge (univ : Set ℕ) ⟨0, trivial⟩ 0).2 inferInstance).2

end MathlibExtTest.SkeletalQuotient
