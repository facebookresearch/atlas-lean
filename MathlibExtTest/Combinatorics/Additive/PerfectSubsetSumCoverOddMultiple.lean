/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverOddMultiple

namespace MetaMathlibExt

open PerfectSubsetSumCover

-- Multiplying the first entry by 3 preserves a perfect 1-cover.
example : IsPerfectMCover 1 (Fin.cons 3 (![2, 4] : Fin 2 → ZMod 8)) := by
  have hs : IsPerfectMCover (2 ^ 0) (Fin.cons 1 (![2, 4] : Fin 2 → ZMod 8)) := by decide
  exact isPerfectMCover_cons_oddMultiple hs ⟨1, by decide⟩

-- A negative odd multiple also works when two tail entries have the same value.
example : IsPerfectMCover 2 (Fin.cons 5 (![2, 2, 4] : Fin 3 → ZMod 8)) := by
  have hs : IsPerfectMCover (2 ^ 1) (Fin.cons 1 (![2, 2, 4] : Fin 3 → ZMod 8)) := by decide
  exact isPerfectMCover_cons_oddMultiple hs ⟨-2, by decide⟩

-- The head may be zero and the tail may be empty.
example : IsPerfectMCover 2 (Fin.cons 0 (Fin.elim0 : Fin 0 → ZMod 1)) := by
  have hs : IsPerfectMCover (2 ^ 1) (Fin.cons 0 (Fin.elim0 : Fin 0 → ZMod 1)) := by decide
  exact isPerfectMCover_cons_oddMultiple hs ⟨1, by decide⟩

-- Both equivalences give concrete replacement and non-coexistence for distinct odd multiples.
example : IsPerfectCover ({7, 2, 4} : Finset (ZMod 8)) := by
  have h := oddMultiple_iff_perfectCover_replace (G := ZMod 8) (n := 3) (by decide)
    (a := 1) (b := 7) (by decide) (by decide)
  exact h.1.mp ⟨-1, by decide⟩ {1, 2, 4} (by decide) (by decide)

example (S : Finset (ZMod 8)) (hS : IsPerfectCover S) : ¬ ((1 : ZMod 8) ∈ S ∧ 7 ∈ S) := by
  have h := oddMultiple_iff_perfectCover_replace (G := ZMod 8) (n := 3) (by decide)
    (a := 1) (b := 7) (by decide) (by decide)
  exact (h.2 (by decide)).mp ⟨-1, by decide⟩ S hS

-- A nonzero even multiple can coexist with its generator and cannot replace it.
example : ¬ ∃ j : ℤ, (2 : ZMod 4) = (2 * j + 1) • (1 : ZMod 4) := by
  have h := oddMultiple_iff_perfectCover_replace (G := ZMod 4) (n := 2) (by decide)
    (a := 1) (b := 2) (by decide) (by decide)
  intro hodd
  exact (h.2 (by decide)).mp hodd {1, 2} (by decide) (by decide)

-- An element outside the cyclic subgroup can coexist too; inserting it after erasure collapses.
example : ¬ ∃ j : ℤ, ((0, 1) : ZMod 2 × ZMod 2) = (2 * j + 1) • ((1, 0) : ZMod 2 × ZMod 2) := by
  have h := oddMultiple_iff_perfectCover_replace (G := ZMod 2 × ZMod 2) (n := 2) (by decide)
    (a := (1, 0)) (b := (0, 1)) (by decide) (by decide)
  intro hodd
  have hbad := h.1.mp hodd {(1, 0), (0, 1)} (by decide) (by decide)
  exact (by decide : ¬ IsPerfectCover (insert (0, 1)
    (({(1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)).erase (1, 0)))) hbad

-- The converse of non-coexistence recovers an odd multiplier from an exhaustive small example.
example : ∃ j : ℤ, (3 : ZMod 4) = (2 * j + 1) • (1 : ZMod 4) := by
  have h := oddMultiple_iff_perfectCover_replace (G := ZMod 4) (n := 2) (by decide)
    (a := 1) (b := 3) (by decide) (by decide)
  exact (h.2 (by decide)).mpr (by decide)

-- The reverse direction for replacement allows equality; the non-coexistence clause does not.
example : ∃ j : ℤ, (1 : ZMod 4) = (2 * j + 1) • (1 : ZMod 4) := by
  have h := oddMultiple_iff_perfectCover_replace (G := ZMod 4) (n := 2) (by decide)
    (a := 1) (b := 1) (by decide) (by decide)
  exact h.1.mpr (fun S hS ha => by rwa [Finset.insert_erase ha])

end MetaMathlibExt
