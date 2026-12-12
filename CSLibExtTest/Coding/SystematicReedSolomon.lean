/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.SystematicReedSolomon
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-! # Tests for systematic Reed–Solomon encoding -/

namespace Cslib.CodingTheory.ReedSolomon

open Polynomial

private noncomputable abbrev sampleEncoder {F : Type*} [Field F] {n k : ℕ}
    (α : Fin n → F) (hkn : k ≤ n) :=
  (encodeLin α).comp (Lagrange.interpolate Finset.univ (α ∘ Fin.castLE hkn))

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def nodes : Fin 4 → ZMod 5 := ![1, 3, 0, 2]

private lemma nodes_injective : Function.Injective nodes := by decide

/-- **Parity coordinates over $\mathbb F_5$.** At the ordered points $(1,3,0,2)$, the message
$(4,3)$ interpolates to $2X+2$ and is sent to $(4,3,2,1)$. -/
example : sampleEncoder nodes (by decide : 2 ≤ 4) ![4, 3] = ![4, 3, 2, 1] := by
  let v := nodes ∘ Fin.castLE (by decide : 2 ≤ 4)
  let p : (ZMod 5)[X] := C 2 * X + C 2
  have hp : p = Lagrange.interpolate Finset.univ v ![4, 3] := by
    apply Lagrange.eq_interpolate_of_eval_eq _ (nodes_injective.comp (Fin.castLE_injective _)).injOn
    · simp only [Finset.card_univ, Fintype.card_fin]
      apply (degree_add_le _ _).trans_lt
      apply max_lt
      · rw [degree_mul, degree_C (by decide : (2 : ZMod 5) ≠ 0), degree_X, zero_add]; decide
      · rw [degree_C (by decide : (2 : ZMod 5) ≠ 0)]; decide
    · intro i _
      fin_cases i <;> simp [p, nodes] <;> decide
  change encode nodes (Lagrange.interpolate Finset.univ v ![4, 3]) = _
  rw [← hp]
  funext i
  fin_cases i <;> simp [encode, nodes, p] <;> decide

example : let E := sampleEncoder nodes (by decide : 2 ≤ 4)
    E.range = code nodes 2 ∧ Module.finrank (ZMod 5) E.range = 2 ∧
      LinearCode.minDist E.range = 3 :=
  (systematicEncode_spec nodes_injective (by decide) (by decide)).2

/-- **Full message dimension.** If $k=n>0$, the encoder on any distinct nodes is the identity. -/
example {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (hn : 1 ≤ n) {α : Fin n → F}
    (hα : Function.Injective α) (m : Fin n → F) : sampleEncoder α (le_refl n) m = m := by
  funext i
  exact (systematicEncode_spec hα hn (le_refl n)).1 m i

end Cslib.CodingTheory.ReedSolomon
