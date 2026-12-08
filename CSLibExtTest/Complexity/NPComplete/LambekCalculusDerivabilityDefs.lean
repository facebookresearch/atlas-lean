/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LambekCalculusDerivabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : LambekCalculusDerivabilityInstance) :
    lambekCalculusDerivabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ LambekCalculusDerivabilityFeasible i := by
  simp [lambekCalculusDerivabilityDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := LambekCalculusDerivabilityInstance

/-- Postfix tokens: `k + 3` is `pₖ`, and `0`, `1`, `2` combine the top two types into a
product, a right division and a left division. -/
example : parse [3] [] = some (.prim 0) ∧ parse [3, 4, 0] [] = some (.mul (.prim 0) (.prim 1)) ∧
    parse [3, 4, 1] [] = some (.over (.prim 0) (.prim 1)) ∧
    parse [3, 4, 2] [] = some (.under (.prim 0) (.prim 1)) := by decide

/-- An operator without its operands, or two types left on the stack, is not a type. -/
example : parse [0] [] = none ∧ parse [3, 3] [] = none := by decide

/-- Every derivable sequent has a nonempty antecedent: the identity rule `A → A` has one type,
the right rules for the divisions ask for a nonempty context, and every other rule keeps a type of
a premise or adds one. -/
private theorem ne_nil_of_derivable {Γ : List LType} {A : LType} (h : Derivable Γ A) :
    Γ ≠ [] := by
  induction h with
  | ax => simp
  | cut _ _ ih _ => intro h; simp only [List.append_eq_nil_iff] at h; exact ih h.1.2
  | rightOver hne => exact hne
  | leftOver => simp
  | rightUnder hne => exact hne
  | leftUnder => simp
  | rightMul _ _ ih _ => intro h; simp only [List.append_eq_nil_iff] at h; exact ih h.1
  | leftMul => simp

/-- The sequent `p₀ → p₀`. -/
private abbrev yes : LambekCalculusDerivabilityInstance := ([[3]], [3])

/-- The sequent `p₀, p₀ \ p₁ → p₁`. -/
private abbrev modus : LambekCalculusDerivabilityInstance := ([[3], [3, 4, 2]], [4])

/-- The sequent `→ p₀` with an empty antecedent. -/
private abbrev no : LambekCalculusDerivabilityInstance := ([], [3])

/-- The decision problem accepts `p₀ → p₀`, an instance of the identity rule. -/
example : lambekCalculusDerivabilityDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, _, _, rfl, rfl, .ax _⟩

/-- It accepts `p₀, p₀ \ p₁ → p₁`, by the left rule for `\` from two identities. -/
example : lambekCalculusDerivabilityDec (bitEncode modus) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, _, _, rfl, rfl, ?_⟩
  exact Derivable.leftUnder (Γ := []) (Δ := []) (.ax _) (.ax (.prim 1))

/-- No sequent with an empty antecedent is derivable, so `→ p₀` is rejected. -/
private theorem no_infeasible : ¬ LambekCalculusDerivabilityFeasible no := by
  rintro ⟨Γ, A, hΓ, -, hd⟩
  have : Γ = [] := by simpa using hΓ.symm
  exact ne_nil_of_derivable hd this

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ lambekCalculusDerivabilityDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [lambekCalculusDerivabilityDec, bitDecode_bitEncode, no_infeasible]⟩

/-- A token list that is not a type is malformed; feasibility asks for the same parses, so such an
instance is also infeasible: `0` alone has no operands. -/
example : ¬ WellFormed (([[0]], [3]) : Inst) ∧
    ¬ LambekCalculusDerivabilityFeasible (([[0]], [3]) : Inst) := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  rintro ⟨Γ, A, hΓ, -⟩
  have h0 : parse [0] [] = none := by decide
  simp [h0] at hΓ

/-- A lone continuation bit is a truncated instance encoding. -/
example : lambekCalculusDerivabilityDec [true] = false := by
  have h : bitDecode (α := LambekCalculusDerivabilityInstance) [true] = none := rfl
  simp [lambekCalculusDerivabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability
