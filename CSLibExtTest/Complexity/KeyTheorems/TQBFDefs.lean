/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.TQBFDefs

namespace MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

open Cslib.Logic.LegacyPL

/-- With the empty prefix, evaluation is satisfaction of the matrix. -/
example (φ : CNF) (a : ℕ → Bool) : EvalQBF [] φ a ↔ CNF.Satisfies a φ :=
  Iff.rfl

/-- `∃ x₀, x₀` holds under every assignment. -/
example (a : ℕ → Bool) : EvalQBF [(true, 0)] [[(0, true)]] a := by
  simp [EvalQBF]

/-- `∀ x₀, x₀` fails under every assignment. -/
example (a : ℕ → Bool) : ¬ EvalQBF [(false, 0)] [[(0, true)]] a := by
  simp [EvalQBF]

/-- `∀ x₀ ∃ x₁, (x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁)` holds: take `x₁ = ¬x₀`. -/
example (a : ℕ → Bool) :
    EvalQBF [(false, 0), (true, 1)] [[(0, true), (1, true)], [(0, false), (1, false)]] a := by
  simp [EvalQBF, Function.update_apply]

/-- `∃ x₁ ∀ x₀, (x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁)` fails: swapping the quantifiers changes the value. -/
example (a : ℕ → Bool) :
    ¬ EvalQBF [(true, 1), (false, 0)] [[(0, true), (1, true)], [(0, false), (1, false)]] a := by
  simp [EvalQBF, Function.update_apply]

/-- The encoding of `∃ x₀, x₀` is in TQBF. -/
example : tqbfDec (MetaMathlibExt.BitstringEncoding.bitEncode
    (([(true, 0)], [[(0, true)]]) : List (Bool × ℕ) × CNF)) = true := by
  simp only [tqbfDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by decide, by decide, ?_⟩
  simp [EvalQBF]

/-- The encoding of `∀ x₀, x₀` is not in TQBF. -/
example : tqbfDec (MetaMathlibExt.BitstringEncoding.bitEncode
    (([(false, 0)], [[(0, true)]]) : List (Bool × ℕ) × CNF)) = false := by
  simp only [tqbfDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, -, h⟩
  simp [EvalQBF] at h

end MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete
