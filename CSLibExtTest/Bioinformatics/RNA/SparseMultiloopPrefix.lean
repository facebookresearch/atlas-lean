/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.SparseMultiloopPrefix

/-! # Tests of the candidate-only partitionable multiloop recurrence -/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.RNA.SparseMultiloopPrefix.Test

open Cslib.Bioinformatics.RNA.SparseZuker
open Cslib.Bioinformatics.RNA.CandidateSparsificationMFE
open Cslib.Bioinformatics.RNA.SparseMultiloopPrefix

-- The branch at start 1 ties its leading-unpaired alternative. Start 0 is a candidate
-- but is not eligible as a leading run of the partitionable fragment starting at 0.
private def leadingTable : ℕ → ℕ → WithTop ℤ
  | 0, 5 => -100
  | 1, 4 => -8
  | 2, 3 => -10
  | _, _ => ⊤

unseal fragWM in
example : wmCandidateStarts leadingTable 3 2 4 = {0, 2} ∧
    leadingCandidateMin leadingTable 3 2 0 4 = -3 ∧
    sparseWMp leadingTable 3 2 0 4 = -3 ∧
    fragWMp leadingTable 3 2 0 5 = -3 := by
  decide +kernel

-- The only available branch starts at 0 and ends before 3. Without the trailing
-- alternative the result would be top; neither of the other alternatives is available.
private def trailingTable : ℕ → ℕ → WithTop ℤ
  | 0, 3 => -10
  | _, _ => ⊤

unseal fragWM in
example : leadingCandidateMin trailingTable 4 1 0 3 = ⊤ ∧
    sparseWM2 trailingTable 4 1 0 4 = ⊤ ∧
    sparseWMp trailingTable 4 1 0 3 = -5 ∧
    fragWMp trailingTable 4 1 0 4 = -5 := by
  decide +kernel

-- Here the suffix at start 1 is not a candidate because two branches beat its closed
-- alternative. The leading-only scan gives -3, but the two-branch alternative gives -12.
private def splitTable : ℕ → ℕ → WithTop ℤ
  | 1, 2 => -9
  | 1, 4 => -12
  | 3, 2 => -8
  | _, _ => ⊤

unseal fragWM in
example : wmCandidateStarts splitTable 2 1 4 = {3} ∧
    leadingCandidateMin splitTable 2 1 0 4 = -3 ∧
    sparseWM2 splitTable 2 1 0 5 = -12 ∧
    sparseWMp splitTable 2 1 0 4 = -12 ∧
    fragWMp splitTable 2 1 0 5 = -12 := by
  decide +kernel

unseal fragWM in
example : leadingCandidateMin leadingTable 3 2 2 4 = ⊤ ∧
    sparseWMp leadingTable 3 2 3 3 = ⊤ ∧ sparseWMp leadingTable 3 2 4 2 = ⊤ := by
  decide +kernel

end Cslib.Bioinformatics.RNA.SparseMultiloopPrefix.Test
