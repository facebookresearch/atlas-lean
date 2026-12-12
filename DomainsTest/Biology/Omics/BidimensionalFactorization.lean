/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.BidimensionalFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Small block-geometry and factorization checks -/

open Domains.Biology.Omics.BidimensionalFactorization Matrix

namespace DomainsTest.Biology.Omics.BidimensionalFactorization

private abbrev dims : Fin 2 → ℕ := fun _ => 1
private abbrev both : {s : Finset (Fin 2) // s.Nonempty} := ⟨Finset.univ, by decide⟩
private abbrev one (i : Fin 2) : {s : Finset (Fin 2) // s.Nonempty} :=
  ⟨{i}, Finset.singleton_nonempty i⟩
private abbrev full : Rectangle 2 2 := (both, both)
private abbrev offDiagonal : Rectangle 2 2 := (one 0, one 1)

-- There are nine distinct module labels; they do not encode an ordering of the groups.
example : Fintype.card (Rectangle 2 2) = 9 := by decide +kernel

-- Two opposite singleton blocks cover both marginals once but leave two entries uncovered.
private def diagonalCover : Fin 3 → Rectangle 2 2 :=
  fun k => if k = 0 then full else if k = 1 then (one 0, one 0) else (one 1, one 1)

example : MarginalCover diagonalCover 0 {1, 2} := by
  refine ⟨by decide, 1, 1, by decide, by decide, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> decide

example : ¬ BlockCover diagonalCover 0 {1, 2} := by
  rintro ⟨_, r, hr, hcounts⟩
  have hcount : ({l ∈ ({1, 2} : Finset (Fin 3)) |
    (0 : Fin 2) ∈ (diagonalCover l).1.val ∧ (1 : Fin 2) ∈ (diagonalCover l).2.val}).card = 0 :=
    by decide
  have hin : (0 : Fin 2) ∈ (diagonalCover 0).1.val ∧ (1 : Fin 2) ∈ (diagonalCover 0).2.val :=
    by decide
  have hzero : (0 : ℕ) = r := by simpa only [hcount, hin, and_self, ↓reduceIte] using hcounts 0 1
  exact (Nat.ne_of_gt hr) hzero.symm

private def factors : Factors dims dims offDiagonal 1 := ⟨fun _ _ => 2, fun _ _ => 3⟩

-- Product of shared factors on the selected block; a different column or row forces a zero.
example : factors.component ⟨0, 0⟩ ⟨1, 0⟩ = 6 := by
  change (∑ _ : Fin 1, (2 : ℝ) * 3) = 6
  norm_num

example : factors.component ⟨0, 0⟩ ⟨0, 0⟩ = 0 ∧ factors.component ⟨1, 0⟩ ⟨1, 0⟩ = 0 := by
  norm_num [Factors.component, factors]

-- Each selected group contributes one coordinate, so this 1-by-1 block has weight two.
example : sizeWeight dims dims offDiagonal = 2 := by norm_num [sizeWeight]

end DomainsTest.Biology.Omics.BidimensionalFactorization
