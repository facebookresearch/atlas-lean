/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.GowersInverseF5
import MathlibExt.Combinatorics.Additive.GowersPhaseLinearization
import Mathlib.Tactic.NormNum

/-! # Tests for the `𝔽₅` inverse theorem -/

open scoped BigOperators ComplexConjugate
open MathlibExt.Combinatorics.Additive.GowersNorm
open MathlibExt.Combinatorics.Additive.GowersUniformityWanted

/-- On `𝔽₅` the identity linear form gives the standard character. -/
example : ∃ e : Module.Dual (ZMod 5) (ZMod 5) ≃+ AddChar (ZMod 5) ℂ,
    ∀ x, e LinearMap.id x = ZMod.stdAddChar x :=
  (exists_zmodFive_dual_equiv (E := ZMod 5)).imp fun _ he x => he LinearMap.id x

open Classical in
/-- At dimension zero the theorem still applies with the largest allowed threshold. -/
example : ∃ (W : Submodule (ZMod 5) (Fin 0 → ZMod 5)) (y : Fin 0 → ZMod 5)
    (φ : (Fin 0 → ZMod 5) → UnitAddCircle),
    (1 / 2 : ℝ) ^ (2 ^ 16 : ℕ) ≤
      ‖𝔼 x ∈ Finset.univ.filter (fun x => x - y ∈ W),
        conj ((AddCircle.toCircle (φ x) : Circle) : ℂ)‖ := by
  classical
  have hU : (1 : ℝ) ≤ gowersNorm 3 (fun _ : Fin 0 → ZMod 5 => (1 : ℂ)) := by
    simpa using norm_expect_le_gowersNorm (fun _ : Fin 0 → ZMod 5 => (1 : ℂ)) (d := 3) (by norm_num)
  obtain ⟨W, y, φ, _, _, h⟩ := u3_inverse_F5 0 (fun _ => 1) (by simp) 1 one_pos le_rfl hU
  exact ⟨W, y, φ, by simpa only [one_mul] using h⟩
