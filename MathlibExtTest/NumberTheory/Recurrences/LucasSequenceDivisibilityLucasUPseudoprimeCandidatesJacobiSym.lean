/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUPseudoprimeCandidatesJacobiSym
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Tests for Lucas pseudoprime candidates

These examples exercise both parities of the second parameter when the first is odd,
both even-parameter Jacobi cases, a negative first parameter, and a composite index.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Lemma 6.1.
-/

namespace MathlibExtTest.NumberTheory.Recurrences
namespace LucasSequenceDivisibilityLucasUPseudoprimeCandidatesJacobiSym

open MetaMathlibExt

example : jacobiSym 17 139 = -1 ∧ jacobiSym 17 26549 = -1 := by
  have h := lucasU_pseudoprime_candidates_jacobiSym ⟨3, -2, by decide⟩
    (by decide) (by decide) (by decide) 5 (by decide) (by decide) (by decide) (by decide)
  have hj := h.2.2.2.2.2.2 (Or.inl (by decide))
  change jacobiSym 17 5 = jacobiSym 17 139 ∧
    jacobiSym 17 5 = jacobiSym 17 26549 at hj
  have hmj : jacobiSym 17 5 = -1 := by norm_num
  rw [hmj] at hj
  exact ⟨hj.1.symm, hj.2.symm⟩

example : jacobiSym 5 377 = -1 ∧ jacobiSym 5 105937 = -1 := by
  have h := lucasU_pseudoprime_candidates_jacobiSym ⟨3, 1, by decide⟩
    (by decide) (by decide) (by decide) 7 (by decide) (by decide) (by decide) (by decide)
  have hj := h.2.2.2.2.2.2 (Or.inl (by decide))
  change jacobiSym 5 7 = jacobiSym 5 377 ∧
    jacobiSym 5 7 = jacobiSym 5 105937 at hj
  have hmj : jacobiSym 5 7 = -1 := by norm_num
  rw [hmj] at hj
  exact ⟨hj.1.symm, hj.2.symm⟩

example : jacobiSym 20 17 = -1 ∧ jacobiSym 20 323 = -1 := by
  have h := lucasU_pseudoprime_candidates_jacobiSym ⟨4, -1, by decide⟩
    (by decide) (by decide) (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  have hj := h.2.2.2.2.2.2 (Or.inr (Or.inl ⟨by decide, by decide⟩))
  change jacobiSym 20 3 = jacobiSym 20 17 ∧
    jacobiSym 20 3 = jacobiSym 20 323 at hj
  have hmj : jacobiSym 20 3 = -1 := by norm_num
  rw [hmj] at hj
  exact ⟨hj.1.symm, hj.2.symm⟩

example : jacobiSym 8 5 = -1 ∧ jacobiSym 8 35 = -1 := by
  have h := lucasU_pseudoprime_candidates_jacobiSym ⟨2, -1, by decide⟩
    (by decide) (by decide) (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  have hj := h.2.2.2.2.2.2 (Or.inr (Or.inr ⟨by decide, by decide⟩))
  change jacobiSym 8 3 = jacobiSym 8 5 ∧
    jacobiSym 8 3 = jacobiSym 8 35 at hj
  have hmj : jacobiSym 8 3 = -1 := by norm_num
  rw [hmj] at hj
  exact ⟨hj.1.symm, hj.2.symm⟩

example : jacobiSym 20 17 = -1 ∧ jacobiSym 20 323 = -1 := by
  have h := lucasU_pseudoprime_candidates_jacobiSym ⟨-4, -1, by decide⟩
    (by decide) (by decide) (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  have hj := h.2.2.2.2.2.2 (Or.inr (Or.inl ⟨by decide, by decide⟩))
  change jacobiSym 20 3 = jacobiSym 20 17 ∧
    jacobiSym 20 3 = jacobiSym 20 323 at hj
  have hmj : jacobiSym 20 3 = -1 := by norm_num
  rw [hmj] at hj
  exact ⟨hj.1.symm, hj.2.symm⟩

example :
    (1 < (lucasU ⟨4, -1, by decide⟩ 9).natAbs ∧
      ¬ (lucasU ⟨4, -1, by decide⟩ 9).natAbs.Prime) ∧
      (1 < (lucasU ⟨4, -1, by decide⟩ 18 / 4).natAbs ∧
        ¬ (lucasU ⟨4, -1, by decide⟩ 18 / 4).natAbs.Prime) := by
  have h := lucasU_pseudoprime_candidates_jacobiSym ⟨4, -1, by decide⟩
    (by decide) (by decide) (by decide) 9 (by decide) (by decide) (by decide) (by decide)
  exact h.2.2.2.2.2.1 (by decide)

example :
    0 < lucasU ⟨-4, -1, by decide⟩ 3 ∧
      0 < lucasU ⟨-4, -1, by decide⟩ 6 / -4 ∧
      Odd (lucasU ⟨-4, -1, by decide⟩ 3) ∧
      Odd (lucasU ⟨-4, -1, by decide⟩ 6 / -4) ∧
      Int.gcd (lucasU ⟨-4, -1, by decide⟩ 3 *
        (lucasU ⟨-4, -1, by decide⟩ 6 / -4)) 80 = 1 := by
  have h := lucasU_pseudoprime_candidates_jacobiSym ⟨-4, -1, by decide⟩
    (by decide) (by decide) (by decide) 3 (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end LucasSequenceDivisibilityLucasUPseudoprimeCandidatesJacobiSym
end MathlibExtTest.NumberTheory.Recurrences
