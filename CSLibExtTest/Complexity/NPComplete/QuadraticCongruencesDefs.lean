/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.QuadraticCongruencesDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticCongruences

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : QuadraticCongruencesInstance) :
    quadraticCongruencesDec (bitEncode i) = true ↔
      WellFormed i ∧ QuadraticCongruencesFeasible i := by
  simp [quadraticCongruencesDec, bitDecode_bitEncode]

/-- The decision problem accepts `(4, 5, 3)`: `x = 2` has `2² = 4 ≡ 4 (mod 5)` and `0 < 2 < 3`. -/
example :
    quadraticCongruencesDec (bitEncode ((4, 5, 3) : QuadraticCongruencesInstance)) = true := by
  have hw : WellFormed ((4, 5, 3) : QuadraticCongruencesInstance) := by unfold WellFormed; decide
  have hf : QuadraticCongruencesFeasible (4, 5, 3) := ⟨2, by decide, by decide, by decide⟩
  simp [quadraticCongruencesDec, bitDecode_bitEncode, hw, hf]

/-- The squares modulo `3` are `0` and `1`, so `x² ≡ 2 (mod 3)` has no solution. -/
private theorem two_mod_three_infeasible : ¬ QuadraticCongruencesFeasible (2, 3, 5) := by
  rintro ⟨x, hx0, hx, hmod⟩
  dsimp only at hx hmod
  interval_cases x <;> exact absurd hmod (by decide)

/-- The decision problem rejects the well-formed instance `(2, 3, 5)`. -/
example : WellFormed ((2, 3, 5) : QuadraticCongruencesInstance) ∧
    quadraticCongruencesDec (bitEncode ((2, 3, 5) : QuadraticCongruencesInstance)) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [quadraticCongruencesDec, bitDecode_bitEncode, two_mod_three_infeasible]⟩

/-- The solution must be below `c`: with `c = 2` the only candidate `x = 1` has `1 ≢ 4`. -/
example : ¬ QuadraticCongruencesFeasible (4, 5, 2) := by
  rintro ⟨x, hx0, hx, hmod⟩
  dsimp only at hx hmod
  interval_cases x; exact absurd hmod (by decide)

/-- The solution must be positive: `x = 0` solves `x² ≡ 0 (mod 4)` but is not allowed. -/
example : ¬ QuadraticCongruencesFeasible (4, 4, 2) := by
  rintro ⟨x, hx0, hx, hmod⟩
  dsimp only at hx hmod
  interval_cases x; exact absurd hmod (by decide)

/-- A zero modulus is malformed, although `x = 2` satisfies `2² ≡ 4 [MOD 0]`. -/
example : QuadraticCongruencesFeasible (4, 0, 3) ∧
    ¬ WellFormed ((4, 0, 3) : QuadraticCongruencesInstance) :=
  ⟨⟨2, by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A zero residue is malformed, although `x = 2` satisfies `2² ≡ 0 (mod 4)`. -/
example : QuadraticCongruencesFeasible (0, 4, 3) ∧
    ¬ WellFormed ((0, 4, 3) : QuadraticCongruencesInstance) :=
  ⟨⟨2, by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : quadraticCongruencesDec [true] = false := by
  have h : bitDecode (α := QuadraticCongruencesInstance) [true] = none := rfl
  simp [quadraticCongruencesDec, h]

end MetaMathlibExt.Complexity.NPComplete.QuadraticCongruences
