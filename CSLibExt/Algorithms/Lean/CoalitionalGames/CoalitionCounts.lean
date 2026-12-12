/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Coalition counts by weight and size

For players `Fin n` with natural-number weights and a distinguished player `i`,
`coalitionBin w i x c` is the set of coalitions of the other players with total weight `x` and
size `c`, and `coalitionCount w i x c` is its number of elements, the table that dynamic programs
for power indices of weighted voting games compute. These keep the names they had in
`WantedExt.ComputerScience.CoalitionCountsWanted`, which states their properties and re-exports
this module.

## References

* Staudacher et al., *Computing power indices for weighted voting games via dynamic programming*,
  Operations Research and Decisions 31(2) (2021), §3,
  https://real.mtak.hu/138847/1/157620-20published.pdf.
-/

open scoped BigOperators

namespace CoalitionCounts

/-- Coalitions of the players other than `i` with weight `x` and size `c`. -/
@[expose] public def coalitionBin {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (x c : ℕ) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ.erase i).powerset).filter (fun S => S.card = c ∧ ∑ j ∈ S, w j = x)

/-- The number of labeled coalitions in the weight-and-size bin `(x, c)`. -/
@[expose] public def coalitionCount {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (x c : ℕ) : ℕ :=
  (coalitionBin w i x c).card

end CoalitionCounts
