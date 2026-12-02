/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss

/-!
# Tests for the bounded-width duplication–random loss model

Genes are numbered from `0`; the examples follow M. Bouvel and D. Rossin, Theoretical Computer
Science 410 (2009), arXiv:0801.2524.
-/

open MetaMathlibExt Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss
open Domains.Biology.ComputationalBiology.WholeGenomeDuplicationRandomLoss (IsStep)

-- The source's Figure 1: a step of width `4` on `1 2 3 4 5 6 7` that keeps the first copies of
-- `4` and `5` gives `1 2 4 5 3 6 7`.
example : IsWindowStep (4 : ℕ∞) [(0 : Fin 7), 1, 2, 3, 4, 5, 6] [0, 1, 3, 4, 2, 5, 6] :=
  ⟨[0, 1], [2, 3, 4, 5], [6], fun x => x = 3 || x = 4, by decide, by simp, by decide⟩

example : WidthObtainable 4 7 1 [0, 1, 3, 4, 2, 5, 6] :=
  ⟨List.finRange 7, rfl,
    ⟨[0, 1], [2, 3, 4, 5], [6], fun x => x = 3 || x = 4, by decide, by simp, by decide⟩⟩

-- A step that keeps every first copy leaves the genome unchanged.
example (g : List (Fin 5)) : IsWindowStep (2 : ℕ∞) g g := isWindowStep_refl _ g

-- Steps of unbounded width are the whole-genome steps.
example : WidthObtainable ⊤ 4 1 [0, 2, 1, 3] :=
  widthObtainable_top_iff.2 ⟨List.finRange 4, rfl, fun x => x = 0 || x = 2, by decide⟩

-- `231` (here `1 2 0`) has one descent, does not start with its smallest entry and does not end
-- with its largest, so it needs a step of width `3`.
def perm120 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

example : ¬ ∃ k ≤ 1, WidthObtainable 2 3 k (List.ofFn perm120) :=
  not_exists_widthObtainable_one_of_mem (by decide) (by decide)

example : ∃ k ≤ 1, WidthObtainable 3 3 k (List.ofFn perm120) :=
  ⟨1, le_rfl, List.finRange 3, rfl, [], [0, 1, 2], [], fun x => x ≠ 0, by decide, by simp,
    by decide⟩

-- `321`, `3142` and `2143` have two descents.
example : permDescents perm321 = 2 ∧ permDescents perm3142 = 2 ∧ permDescents perm2143 = 2 :=
  ⟨permDescents_perm321, permDescents_perm3142, permDescents_perm2143⟩

-- For `K = 2` the excluded permutations of three entries are `231` and `312`.
example : (Finset.univ.filter fun δ : Equiv.Perm (Fin 3) =>
    permDescents δ = 1 ∧ δ 0 ≠ 0 ∧ δ (Fin.last 2) ≠ Fin.last 2).card = 2 := by
  decide

-- The source's Example 10: for `K = 4` there are `8` excluded permutations of five entries, and
-- `11` excluded patterns in all.
example : (Finset.univ.filter fun δ : Equiv.Perm (Fin 5) =>
    permDescents δ = 1 ∧ δ 0 ≠ 0 ∧ δ (Fin.last 4) ≠ Fin.last 4).card = 8 :=
  card_mem (K := 4) (by norm_num)

example : (({⟨3, perm321⟩, ⟨4, perm3142⟩, ⟨4, perm2143⟩} : Finset (Σ m, Equiv.Perm (Fin m))) ∪
    (Finset.univ.filter fun δ : Equiv.Perm (Fin 5) =>
      permDescents δ = 1 ∧ δ 0 ≠ 0 ∧ δ (Fin.last 4) ≠ Fin.last 4).map
        (Function.Embedding.sigmaMk 5)).card = 11 :=
  card_oneStepBasis (K := 4) (by norm_num)

-- Deleting an entry and inserting a fixed point, on one-line notations.
example : Excluded.deleteAt [3, 0, 2, 1] 2 = [2, 0, 1] := by decide

example : Excluded.insertFixed 1 [1, 0] = [2, 1, 0] := by decide

-- Position `2` of `1 0 2 4 3` is separating, position `3` is not.
example : Excluded.IsSep [1, 0, 2, 4, 3] 2 ∧ ¬ Excluded.IsSep [1, 0, 2, 4, 3] 3 := by decide

-- `2 0 1` has two inversions.
example : Steps.listInv [2, 0, 1] = 2 := by decide
