/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PooledRankings
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.SocialChoice.PooledRankings

open MathlibExt.GameTheory.SocialChoice.PooledRankings MathlibExt.Order

-- Different raw ties, same complete ranking: the lower two candidates tie only in P.
private def leftScore : Fin 3 → ℤ := ![4, -1, -1]
private def rightScore : Fin 3 → ℤ := ![3, 1, -7]

example : byScore leftScore = byScore rightScore ∧
    byScore (fun c => leftScore c + rightScore c) = byScore leftScore := by
  have h : byScore leftScore = byScore rightScore := by
    apply StrictTotalOrder.ext; funext a b; apply propext
    fin_cases a <;> fin_cases b <;> norm_num [byScore, leftScore, rightScore]
  exact ⟨h, byScore_add _ _ h⟩

-- The independent round counts check that no elimination depended on resolving a tied minimum.
-- The second election uses all original ballots restricted to the remaining two candidates.
private abbrev R := Equiv.Perm (Fin 3)
private def abc : R := Equiv.refl _
private def cba : R := Equiv.swap 0 2
private def bca : R := (finRotate 3).symm
private def cab : R := finRotate 3
private def P := Multiset.replicate 3 abc + Multiset.replicate 2 cba
private def Q := Multiset.replicate 3 abc + Multiset.replicate 3 bca + Multiset.replicate 2 cab
private def firsts (S : Multiset R) := fun a : Fin 3 => S.countP (fun r => r a = 0)
private def duel (S : Multiset R) (a b : Fin 3) :=
  (S.countP (fun r => r a < r b), S.countP (fun r => r b < r a))

example : (firsts P 0, firsts P 1, firsts P 2) = (3, 0, 2) ∧
    duel P 0 2 = (3, 2) ∧ duel P 1 2 = (3, 2) ∧ runoffRanking P = [0, 1, 2] := by decide

example : (firsts Q 0, firsts Q 1, firsts Q 2) = (3, 3, 2) ∧
    duel Q 0 1 = (5, 3) ∧ duel Q 1 2 = (6, 2) ∧ runoffRanking Q = [0, 1, 2] := by decide

example : let S := P + Q
    (firsts S 0, firsts S 1, firsts S 2) = (6, 3, 4) ∧
    duel S 2 0 = (7, 6) ∧ duel S 0 1 = (8, 5) ∧ runoffRanking S = [2, 0, 1] := by decide

end MathlibExtTest.GameTheory.SocialChoice.PooledRankings
