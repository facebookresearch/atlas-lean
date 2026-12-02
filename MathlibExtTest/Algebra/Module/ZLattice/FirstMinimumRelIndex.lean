/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Module.ZLattice.FirstMinimumRelIndex

open MeasureTheory

-- Both inequalities of Gaudron–Rémond's Lemme 3.4, lattice form.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L₁ L₂ : Submodule ℤ E}
    (h : L₁ ≤ L₂) (h₁ : L₁ ≠ ⊥) (hd : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup ≠ 0) :
    ZLattice.firstMinimum L₂ ≤ ZLattice.firstMinimum L₁ ∧
      ZLattice.firstMinimum L₁ ≤
        (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) * ZLattice.firstMinimum L₂ :=
  ZLattice.firstMinimum_le_relIndex_mul_firstMinimum h h₁ hd

-- For two lattices of a Euclidean space the index is finite: it is the ratio of the covolumes.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) (h₁ : L₁ ≠ ⊥) :
    ZLattice.firstMinimum L₁ ≤
      (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) * ZLattice.firstMinimum L₂ := by
  refine (ZLattice.firstMinimum_le_relIndex_mul_firstMinimum h h₁ ?_).2
  intro h0
  have hq := ZLattice.covolume_div_covolume_eq_relIndex' L₁ L₂ h
  rw [h0, Nat.cast_zero, div_eq_zero_iff] at hq
  rcases hq with hq | hq
  · exact (ZLattice.covolume_pos L₁ volume).ne' hq
  · exact (ZLattice.covolume_pos L₂ volume).ne' hq
