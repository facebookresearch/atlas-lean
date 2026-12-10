/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsStrongLucasPseudoprimeNatAbsLucasU
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.Recurrences.DegenerateLucasParameters

/-! # Tests for strong Lucas pseudoprimes among Lucas terms

Three examples apply the theorem at the prime index seven to nondegenerate pairs,
one in each parameter case, and produce the composite terms 377, 5473 and 169.
A fourth example uses the second-kind Lucas pseudoprime index nine for (4, -1)
and produces the composite term 98209.

## References

- Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, Theorem 6.2.
-/

namespace MathlibExtTest.NumberTheory.Recurrences
namespace LucasSequenceDivisibilityIsStrongLucasPseudoprimeNatAbsLucasU

open MetaMathlibExt

private theorem nondegenerate (L : LucasSequenceParams) (hp : L.p ≠ 0)
    (hd : 0 < L.p ^ 2 - 4 * L.q) : IsNondegenerateLucasPair L.p L.q := by
  refine ⟨L.q_ne_zero, ?_⟩
  intro α β hsum hprod hf
  have hc := lucas_degenerate_cases L.p L.q α β hsum hprod (lucasU L) (lucasV L)
    ⟨rfl, rfl, lucasU_add_two L⟩ rfl rfl (lucasV_add_two L) (Or.inr hf)
  rcases hc with h | ⟨M, _, h | h | h | h | h⟩
  · exact L.q_ne_zero h.1
  · have := h.2.2.2; omega
  · exact hp h.2.1
  · have := h.2.2.2; nlinarith [sq_nonneg M]
  · have := h.2.2.2; nlinarith [sq_nonneg M]
  · have := h.2.2.2; nlinarith [sq_nonneg M]

example : IsStrongLucasPseudoprime ⟨3, 1, by decide⟩ 377 := by
  let L : LucasSequenceParams := ⟨3, 1, by decide⟩
  have ht : (lucasU L 7).natAbs = 377 := by decide
  rw [← ht]
  apply isStrongLucasPseudoprime_natAbs_lucasU L
    (nondegenerate L (by decide) (by decide)) (by decide) (by decide) 7 (by decide)
    (Or.inl ⟨by norm_num, by decide⟩) (by decide)
  · intro _ _; decide
  · intro _; rw [ht]; norm_num
  · exact Or.inl (by decide)

example : IsStrongLucasPseudoprime ⟨4, -1, by decide⟩ 5473 := by
  let L : LucasSequenceParams := ⟨4, -1, by decide⟩
  have ht : (lucasU L 7).natAbs = 5473 := by decide
  rw [← ht]
  apply isStrongLucasPseudoprime_natAbs_lucasU L
    (nondegenerate L (by decide) (by decide)) (by decide) (by decide) 7 (by decide)
    (Or.inl ⟨by norm_num, by decide⟩) (by decide)
  · intro _ _; decide
  · intro _; rw [ht]; norm_num
  · exact Or.inr (Or.inl ⟨by decide, by decide⟩)

example : IsStrongLucasPseudoprime ⟨2, -1, by decide⟩ 169 := by
  let L : LucasSequenceParams := ⟨2, -1, by decide⟩
  have ht : (lucasU L 7).natAbs = 169 := by decide
  rw [← ht]
  apply isStrongLucasPseudoprime_natAbs_lucasU L
    (nondegenerate L (by decide) (by decide)) (by decide) (by decide) 7 (by decide)
    (Or.inl ⟨by norm_num, by decide⟩) (by decide)
  · intro _ _; decide
  · intro _; rw [ht]; norm_num
  · exact Or.inr (Or.inr ⟨by decide, by decide⟩)

example : IsStrongLucasPseudoprime ⟨4, -1, by decide⟩ 98209 := by
  let L : LucasSequenceParams := ⟨4, -1, by decide⟩
  have ht : (lucasU L 9).natAbs = 98209 := by decide
  have hm : IsLucasPseudoprimeSecondKind L 9 := by
    refine ⟨by decide, by decide, by norm_num, by decide, ?_⟩
    norm_num [L, lucasU, Int.ModEq]
  rw [← ht]
  apply isStrongLucasPseudoprime_natAbs_lucasU L
    (nondegenerate L (by decide) (by decide)) (by decide) (by decide) 9 (by decide)
    (Or.inr hm) (by decide)
  · intro ho _; exact False.elim ((by decide : ¬ Odd L.p) ho)
  · intro hp; norm_num at hp
  · exact Or.inr (Or.inl ⟨by decide, by decide⟩)

end LucasSequenceDivisibilityIsStrongLucasPseudoprimeNatAbsLucasU
end MathlibExtTest.NumberTheory.Recurrences
