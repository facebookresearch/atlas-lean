/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LinearlyDisjointSexticTwinsWithCommonNormalClosure

import Mathlib.Tactic

open MetaMathlibExt Polynomial

example :
    let f : ℚ[X] := X ^ 6 + X ^ 4 + X + 3
    ∃ A K : IntermediateField ℚ f.SplittingField,
      A.LinearDisjoint K ∧ IsEmpty (A ≃ₐ[ℚ] K) ∧ Module.finrank ℚ (↥(A ⊔ K)) = 36 := by
  intro f
  obtain ⟨e, d, h⟩ := linearly_disjoint_sextic_twins_common_normal_closure
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ne, disjoint, rank, _⟩ := h
  exact ⟨_, _, disjoint, ne, rank⟩

example :
    ∃ q : Fin 3 → (ZMod 311)[X], Function.Injective q ∧
      ∀ j, Irreducible (q j) ∧ (q j).natDegree = 2 := by
  obtain ⟨q, inj, degrees, _⟩ := prime_reductions_sextic_twin.2.2
  exact ⟨q, inj, fun j ↦ ⟨(degrees j).2.1, by fin_cases j <;> exact (degrees _).2.2⟩⟩
