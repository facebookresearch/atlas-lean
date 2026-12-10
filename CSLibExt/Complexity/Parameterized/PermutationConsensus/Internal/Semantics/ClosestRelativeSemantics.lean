/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestPermWordFamily
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestFixedAnchor
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestBlockMetricTransport
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationRelativeFamily

/-! # Closest Relative Semantics -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

/- Mode selects exactly one of the two permutation move metrics. -/
def selectedRelativeMove (block : Bool) : Move := if block then .blockInterchange else .swap

/- The only remaining external semantic obligation for block-mode normalization. -/
def BlockPairMetricAt (n d : ℕ) : Prop :=
  ∀ p q : Perm (Fin n),
    within (.moves .blockInterchange) (permWord p) (permWord q) d = true ↔
      moveCount ((successor p)⁻¹ * successor q) ≤ 2*d

variable {n : ℕ}

/- The concrete relative-table generator fixes the same anchor as the semantic representation. -/
lemma swapTable_eq_anchored (p q : Perm (Fin n)) :
    PermutationRelativeTable.swapTable p q = anchored (p⁻¹*q) := by
  change (anchored p)⁻¹ * anchored q = anchored (p⁻¹*q)
  rw [anchored_mul, anchored_inv]

/- Exact swap-mode join, with no metric assumption. -/
theorem solveRelative_normalized_swap (p : Perm (Fin n)) (qs : List (Perm (Fin n))) (d : ℕ) :
    solveRelative false d (qs.map (PermutationRelativeFamily.relative false p)) =
      accepts (.moves .swap) .closest none ((p :: qs).map permWord, d) := by
  have hrows : qs.map (PermutationRelativeFamily.relative false p) = (qs.map (fun q => p⁻¹*q)).map
    anchored := by
    rw [List.map_map]
    apply List.map_congr_left
    intro q _
    exact swapTable_eq_anchored p q
  rw [hrows, anchored_solveRelative_iff, List.map_cons]
  exact Bool.eq_iff_iff.mpr (accepts_swap_iff_relative p qs d).symm

/- Exact block-mode join, conditional only on the original pair distance formula at `n,d`. -/
theorem solveRelative_normalized_block (p : Perm (Fin n)) (qs : List (Perm (Fin n))) (d : ℕ)
    (hMetric : BlockPairMetricAt n d) :
    solveRelative true (2*d) (qs.map (PermutationRelativeFamily.relative true p)) =
      accepts (.moves .blockInterchange) .closest none ((p :: qs).map permWord, d) := by
  apply Bool.eq_iff_iff.mpr
  change solveRelative true (2*d) (qs.map (relativeBlockTable p)) = true ↔ _
  exact (solveRelative_block_iff p qs d hMetric).trans (accepts_permWord_family_iff
    .blockInterchange d p qs).symm

/- Uniform semantic normalization for the actual relative-family encoding. The pair metric is
required only when `block = true`; swap mode is unconditional. -/
theorem solveRelative_normalized (block : Bool) (p : Perm (Fin n)) (qs : List (Perm (Fin n))) (d :
  ℕ)
    (hMetric : block = true → BlockPairMetricAt n d) :
    solveRelative block (if block then 2*d else d) (qs.map (PermutationRelativeFamily.relative
      block p)) =
      accepts (.moves (selectedRelativeMove block)) .closest none ((p :: qs).map permWord, d) := by
  cases block
  · exact solveRelative_normalized_swap p qs d
  · exact solveRelative_normalized_block p qs d (hMetric rfl)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
