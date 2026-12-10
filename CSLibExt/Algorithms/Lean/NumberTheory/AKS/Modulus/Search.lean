/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Spec

/-!
# The bounded search for an AKS modulus

The search `aksRAux n fuel r` never returns a value below its start `r`, and it returns an AKS
modulus no larger than `s` as soon as some AKS modulus `s` lies in its range
`r, r + 1, …, r + fuel - 1`.
-/

public section

namespace Cslib.Algorithms.Lean.AKS.Modulus

open Cslib.Algorithms.Lean.AKS

/-- **The search never goes below its start.** For all `fuel` and `r`, the bounded search
`aksRAux n fuel r` returns a number at least `r`. -/
theorem le_aksRAux (n : ℕ) : ∀ fuel r : ℕ, r ≤ aksRAux n fuel r
  | 0, _ => le_rfl
  | fuel + 1, r => by
    rw [aksRAux]
    split_ifs
    · exact le_rfl
    · exact (Nat.le_succ r).trans (le_aksRAux n fuel (r + 1))

/-- **The search finds an AKS modulus in its range.** If `s` is an AKS modulus for `n` with
`r ≤ s < r + fuel`, then the bounded search `aksRAux n fuel r` returns an AKS modulus for `n`
that is at most `s`. -/
theorem aksRAux_spec (n : ℕ) : ∀ fuel r s : ℕ, r ≤ s → s < r + fuel →
    IsGoodModulus n s → IsGoodModulus n (aksRAux n fuel r) ∧ aksRAux n fuel r ≤ s
  | 0, _, _, hrs, hs, _ => by omega
  | fuel + 1, r, s, hrs, hs, hg => by
    rw [aksRAux]
    split_ifs with h
    · exact ⟨h, hrs⟩
    · have hne : r ≠ s := by
        rintro rfl
        exact h hg
      exact aksRAux_spec n fuel (r + 1) s (by omega) (by omega) hg

end Cslib.Algorithms.Lean.AKS.Modulus
