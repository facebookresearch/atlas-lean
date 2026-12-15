/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding

/-! # Encoded SNP–fragment matrices

The common matrix encoding used by minimum error correction and compass-graph removal
problems. The existing full names are retained when their definitions leave `WantedExt`.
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

namespace WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
  (MinimumErrorCorrectionInstance)

/-- **Allele of a matrix entry.** The code `0` is `some false` (allele `0`), `1` is `some true`
(allele `1`), and every other natural number is `none` (the entry `-`).

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2 (SNP–fragment matrix). -/
def entryOfCode : ℕ → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

/-- **SNP–fragment matrix of an instance.** For an instance `(m, rows, K)`, fragment `r` reads
`entryOfCode` of entry `k` of row `r` at SNP `k < m`, with a missing entry read as `2`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2 (SNP–fragment matrix). -/
def matrixOf (i : MinimumErrorCorrectionInstance) : Fin i.2.1.length → Fin i.1 → Option Bool :=
  fun r k => entryOfCode ((i.2.1.get r).getD k 2)

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
