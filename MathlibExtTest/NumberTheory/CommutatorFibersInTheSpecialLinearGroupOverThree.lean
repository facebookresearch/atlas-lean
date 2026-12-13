/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CommutatorFibersInTheSpecialLinearGroupOverThree

open Matrix
open scoped commutatorElement

example :
    let G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
    let i : G := ⟨!![0, 1; 2, 0], by decide +kernel⟩
    let u : G := ⟨!![1, 1; 0, 1], by decide +kernel⟩
    i ∈ commutator G ∧ u ∉ commutator G ∧
      Nat.card {z : G × G // ⁅z.1, z.2⁆ = i} = 64 ∧
      Nat.card {z : G × G // ⁅z.1, z.2⁆ = u} = 0 := by
  intro G i u
  obtain ⟨_, _, _, h⟩ := MetaMathlibExt.commutator_fibers_in_the_special_linear_group_over_three
  have ti : Matrix.trace i.1 = 0 := by decide +kernel
  have tu : Matrix.trace u.1 ≠ 0 := by decide +kernel
  have hi : i ≠ 1 ∧ i ≠ -1 := by
    constructor <;> intro h <;> have t := congrArg (fun x : G ↦ x.1 0 1) h <;>
      first | exact (by decide : (1 : ZMod 3) ≠ 0) t |
        exact (by decide : (1 : ZMod 3) ≠ -0) t
  have hu : u ≠ 1 ∧ u ≠ -1 := by
    constructor <;> intro h <;> have t := congrArg (fun x : G ↦ x.1 0 1) h <;>
      first | exact (by decide : (1 : ZMod 3) ≠ 0) t |
        exact (by decide : (1 : ZMod 3) ≠ -0) t
  obtain ⟨mi, ci⟩ := h i
  obtain ⟨mu, cu⟩ := h u
  refine ⟨mi.mpr (Or.inr (Or.inr ti)),
    fun w ↦ (mu.mp w).elim hu.1 (fun a ↦ a.elim hu.2 tu), ?_, ?_⟩
  · simpa [hi.1, hi.2, ti] using ci
  · simpa [hu.1, hu.2, tu] using cu
