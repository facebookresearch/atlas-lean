/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# MINIMUM ERROR CORRECTION: instances and well-formedness

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.MinimumErrorCorrectionWanted` and of the problems built on it use,
moved here from that module so that proofs can import them from `CSLibExt`.

Source: R. Cilibrasi, L. van Iersel, S. Kelk and J. Tromp, "The complexity of the single
individual SNP haplotyping problem", Algorithmica 49 (2007), 13-36,
doi:10.1007/s00453-007-0029-z, arXiv:q-bio/0508012, Section II.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection

/-- An instance: the number `m` of columns (SNP sites), the rows (fragments) of the SNP matrix
with entries `0`, `1`, or `2` for a hole, and the bound `K`. -/
abbrev MinimumErrorCorrectionInstance := ℕ × List (List ℕ) × ℕ

/-- Well-formedness of an instance: every row has length `m` and entries in `{0, 1, 2}`. -/
def WellFormed (i : MinimumErrorCorrectionInstance) : Prop :=
  ∀ r ∈ i.2.1, r.length = i.1 ∧ ∀ x ∈ r, x ≤ 2

end MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
