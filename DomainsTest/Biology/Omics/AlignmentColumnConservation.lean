/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.AlignmentColumnConservation
import Mathlib.Tactic.NormNum

open Domains.Biology.Omics.AlignmentColumnConservation
open scoped BigOperators

namespace DomainsTest.Biology.Omics.AlignmentColumnConservation

-- Use symbol 0 for a residue and 20 for the gap; the other 19 residues are absent.
private def counts (residue gap : ℕ) (a : Fin 21) : ℕ :=
  if a = 0 then residue else if a = 20 then gap else 0

private def histogram (column : Fin 3 → Fin 21) (a : Fin 21) : ℕ :=
  (Finset.univ.filter fun r => column r = a).card

-- The constant column has one arrangement. Replacing row 0 or row 1 by a gap
-- gives three arrangements, one for each position the unique gap could occupy.
example : Nat.multinomial Finset.univ (histogram fun _ => 0) = 1 ∧
    Nat.multinomial Finset.univ (histogram (Function.update (fun _ => 0) 0 20)) = 3 ∧
    Nat.multinomial Finset.univ (histogram (Function.update (fun _ => 0) 1 20)) = 3 := by
  decide +kernel

-- Moving back from the single-gap column can give the all-residue column.
-- The columns with one and with two gaps each have three arrangements.
example : Nat.multinomial Finset.univ (counts 2 1) = 3 ∧
    Nat.multinomial Finset.univ (counts 1 2) = 3 ∧
    Nat.multinomial Finset.univ (counts 3 0) = 1 := by
  decide +kernel

private theorem total_pure : (∑ a, counts 3 0 a) = 3 := by decide +kernel
private theorem total_split : (∑ a, counts 2 1 a) = 3 := by decide +kernel
private theorem total_one : (∑ a, counts 1 0 a) = 1 := by decide +kernel

-- The absent destination is allowed: a fully conserved column gives log 3.
example : conservationScore (counts 3 0) total_pure 0 20 (by decide) (by decide) =
    Real.log 3 := by
  rw [conservationScore_eq_log_ratio]
  norm_num [counts]

-- Replacing the one gap by the dominant residue reaches the lower bound.
example : conservationScore (counts 2 1) total_split 20 0 (by decide) (by decide) =
    -Real.log 3 := by
  rw [conservationScore_eq_log_ratio]
  convert Real.log_inv (3 : ℝ) using 1
  norm_num [counts]

-- In the 2:1 column, making the counts 1:2 leaves the entropy unchanged.
example : conservationScore (counts 2 1) total_split 0 20 (by decide) (by decide) = 0 := by
  rw [conservationScore_eq_log_ratio]
  norm_num [counts, Real.log_one]

-- For a single aligned protein both the original and new columns have one arrangement.
example : Nat.multinomial Finset.univ (counts 1 0) = 1 ∧
    Nat.multinomial Finset.univ (counts 0 1) = 1 := by decide +kernel

example : conservationScore (counts 1 0) total_one 0 20 (by decide) (by decide) = 0 := by
  rw [conservationScore_eq_log_ratio]
  norm_num [counts, Real.log_one]

-- Client: the positive and upper-extremal cases are usable via public characterizations.
example : 0 < conservationScore (counts 3 0) total_pure 0 20 (by decide) (by decide) ∧
    conservationScore (counts 3 0) total_pure 0 20 (by decide) (by decide) = Real.log 3 := by
  exact ⟨(conservationScore_pos_iff _ _ _ _ _ _).2 (by decide),
    (conservationScore_eq_log_total_iff _ _ _ _ _ _).2 (by decide)⟩

end DomainsTest.Biology.Omics.AlignmentColumnConservation
