/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.GaleShapley
public import Mathlib.Data.Fin.VecNotation

/-!
# Week 3 worked trace: deferred acceptance on a 3×3 market

Proposers `A, B, C` are `0, 1, 2`; receivers `x, y, z` are `0, 1, 2`. A ranking `σ` lists
choices: `σ k` is the `k`-th choice.

* `A : x, y, z`, `B : x, z, y`, `C : y, x, z`;
* `x : B, A, C`, `y : A, C, B`, `z : A, B, C`.
-/

@[expose] public section

namespace MatchingMarketsThreeApplicantTrace

open Cslib.Algorithms.Lean.Matching.GaleShapley
open MathlibExt.Combinatorics.Matching.GaleShapley (IsStable PerfectMatching)

/-- Proposers' rankings `A : x,y,z`, `B : x,z,y`, `C : y,x,z`. -/
def props : Fin 3 → Equiv.Perm (Fin 3) := ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1]

/-- Receivers' rankings `x : B,A,C`, `y : A,C,B`, `z : A,B,C`. -/
def recvs : Fin 3 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.refl _]

/-- The encoded rankings are the lists of the guide. -/
theorem rankings :
    (List.finRange 3).map (fun m => (List.finRange 3).map (props m)) = [[0,1,2],[0,2,1],[1,0,2]] ∧
    (List.finRange 3).map (fun w => (List.finRange 3).map (recvs w)) = [[1,0,2],[0,2,1],[0,1,2]] := by
  decide +kernel

/-- Holders of `x, y, z` after `k = 0, …, 6` steps of the library's run (least free proposer
first): `x` holds `A` after step 1 and `B` from step 2 on; `y` holds `A` from step 3; `z` holds
`C` after step 6. -/
theorem trace_holders :
    (List.range 7).map (fun k => (List.finRange 3).map (fun w => (run props recvs k (init 3)).holder[w])) =
      [[none, none, none], [some 0, none, none], [some 1, none, none], [some 1, some 0, none],
       [some 1, some 0, none], [some 1, some 0, none], [some 1, some 0, some 2]] := by
  decide +kernel

/-- Provisional holder versus final partner: `x` holds `A` after the first step but is finally
matched with `B`. -/
theorem provisional_vs_final :
    (run props recvs 1 (init 3)).holder[(0 : Fin 3)] = some 0 ∧
      (galeShapley props recvs).holder[(0 : Fin 3)] = some 1 := by
  decide +kernel

/-- Final matching `A–y, B–x, C–z`, i.e. the transposition of `0` and `1`. -/
theorem final_matching : gsMatching props recvs = Equiv.swap 0 1 := by
  apply Equiv.ext
  exact (by decide +kernel : ∀ i, gsMatching props recvs i = Equiv.swap 0 1 i)

/-- Proposal counts `A : 2`, `B : 1`, `C : 3`; six proposals in total, so the measure
`∑ (3 - next)` ends at `3` from `9`. -/
theorem proposal_counts :
    (List.finRange 3).map (fun m => (galeShapley props recvs).next[m]) = [2, 1, 3] ∧
      remaining (galeShapley props recvs) = 3 := by
  refine ⟨by decide +kernel, ?_⟩
  decide +kernel

/-- The rejected suitor's bound: `A` was rejected by `x` (his rank-0 choice), so no stable
matching pairs `A` with `x`. -/
theorem A_not_stably_with_x {ν : PerfectMatching (Fin 3) (Fin 3)}
    (hν : IsStable (mprefs props) (wprefs recvs) ν) : ν 0 ≠ 0 := by
  intro h
  have hb := le_rank_of_rejected (galeShapley_spec props recvs).1 hν 0 (b := 1)
    (by decide +kernel) (by decide +kernel)
  rw [h] at hb
  exact absurd hb (by decide +kernel)

/-- The output is stable (instance of the library theorem). -/
theorem final_stable : IsStable (mprefs props) (wprefs recvs) (Equiv.swap 0 1) :=
  final_matching ▸ isStable_gsMatching props recvs

open Cslib.Algorithms.Lean.Matching.GaleShapley

/-- Reverse the roles: holders are now A, B, C and entries name x, y, z. The last three offers
are all from z: first A declines, then B declines, then C accepts. -/
theorem reverse_holders_and_counts :
    (List.range 6).map (fun k => (List.finRange 3).map (fun a =>
      (run recvs props k (init 3)).holder[a])) =
    [[none,none,none], [none,some 0,none], [some 1,some 0,none],
      [some 1,some 0,none], [some 1,some 0,none], [some 1,some 0,some 2]] ∧
    (List.finRange 3).map (fun w => (galeShapley recvs props).next[w]) = [1,1,3] := by
  decide +kernel

/-- At any invariant state a receiver holds someone at least as good as each proposer
who has already offered there; the receiver never retains her first proposer by fiat. -/
theorem holder_beats_offers {n : ℕ} {mp wp : Fin n → Equiv.Perm (Fin n)} {s : State n}
    (hs : Inv mp wp s) {w b : Fin n} (hw : s.holder[w] = some b) {a k : Fin n}
    (offered : k.val < s.next[a]) (target : mp a k = w) :
    (wp w).symm b ≤ (wp w).symm a := by
  obtain ⟨v,hv,le⟩ := hs.held a k offered
  subst w
  rw [hw] at hv
  exact Option.some.inj hv ▸ le

open Cslib.Algorithms.Lean.Matching.GaleShapley

/-- Two proposers with the same top choice and a receiver who prefers the second proposer
require exactly three proposals, attaining `2 * (2 - 1) + 1`. -/
theorem three_proposals_two_applicants :
    ∑ a : Fin 2, (galeShapley (fun _ => Equiv.refl (Fin 2))
      (fun _ => Equiv.swap (0 : Fin 2) 1)).next[a] = 3 := by decide +kernel

end MatchingMarketsThreeApplicantTrace
