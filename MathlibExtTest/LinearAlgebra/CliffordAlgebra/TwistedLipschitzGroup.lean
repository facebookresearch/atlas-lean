/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CliffordAlgebra.TwistedLipschitzGroup
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.CliffordAlgebra.Inversion
import Mathlib.Tactic.NormNum

/-! # Tests for the twisted Lipschitz group -/

open CliffordAlgebra

noncomputable section

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

-- In the zero form no vector is invertible, but the scalar -1 is an even stabilizing unit.
example :
    let Q : QuadraticForm ℚ ℚ := 0
    ∃ x : twistedLipschitzGroup Q, x ∈ evenTwistedLipschitzGroup Q ∧
      x.val ∉ lipschitzGroup Q := by
  intro Q
  let a : (CliffordAlgebra Q)ˣ := -1
  have ha : a ∈ twistedLipschitzGroup Q := by
    intro v
    exact ⟨v, by simp [a]⟩
  refine ⟨⟨a, ha⟩, (even Q).neg_mem (even Q).one_mem, ?_⟩
  have he : (Units.val ⁻¹' Set.range (ι Q) : Set (CliffordAlgebra Q)ˣ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro u ⟨v, hv⟩
    have h := (isUnit_ι_iff (Q := Q)).mp (hv ▸ u.isUnit : IsUnit (ι Q v))
    simp [Q] at h
  rw [lipschitzGroup, he, Subgroup.closure_empty, Subgroup.mem_bot]
  intro h
  have hs := congrArg (ExteriorAlgebra.algebraMapInv (R := ℚ) (M := ℚ)) (congrArg Units.val h)
  norm_num [a] at hs

-- On the line of an invertible vector the grade twist reverses the sign, unlike raw conjugation.
example {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (v : V) (hv : Q v ≠ 0) :
    ∃ x : twistedLipschitzGroup Q, (x.val : CliffordAlgebra Q) = ι Q v ∧
      ι Q (twistedLipschitzRepresentation Q x v) = -ι Q v := by
  obtain ⟨u, hu⟩ := isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr hv)
  have hx : u ∈ lipschitzGroup Q := Subgroup.subset_closure ⟨v, hu.symm⟩
  let x : twistedLipschitzGroup Q := ⟨u, lipschitzGroup.involute_act_ι_mem_range_ι hx⟩
  refine ⟨x, hu, ?_⟩
  rw [ι_twistedLipschitzRepresentation]
  change involute (u : CliffordAlgebra Q) * ι Q v * ↑u⁻¹ = -ι Q v
  rw [hu, involute_ι, ← hu]
  simp [mul_assoc]
