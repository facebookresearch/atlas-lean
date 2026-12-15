/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.InitialSegmentShape
public import MathlibExt.Algebra.Homology.Embedding.StupidTruncNested

/-!
# Finite initial cochain intervals

The cochain shape on `Fin (q+1)` and its inclusion into the natural cochain shape
are obtained by reversing the canonical chain initial segment. This file supplies
relation-reflection and incoming-closure instances for that dual embedding.
-/

@[expose] public section

namespace ComplexShape.NatInitialInterval

/-- The finite chain shape is the canonical noncyclic initial segment. -/
abbrev downShape (q : ℕ) := ComplexShape.downNatInitialSegment q

/-- The finite chain embedding is the canonical initial-segment embedding. -/
abbrev downEmbedding (q : ℕ) := ComplexShape.embeddingDownNatInitialSegment q

/-- Relation reflection for the canonical finite chain embedding. -/
theorem downEmbedding_isRelIff (q : ℕ) : (downEmbedding q).IsRelIff := inferInstance

/-- The image of the canonical finite chain embedding is outgoing-closed. -/
theorem downEmbedding_isTruncGE (q : ℕ) : (downEmbedding q).IsTruncGE := inferInstance

/-- The ordinary cochain successor shape on the finite interval `{0,…,q}`. -/
abbrev upShape (q : ℕ) := (ComplexShape.downNatInitialSegment q).symm

/-- Include the finite cochain interval into the natural cochain shape by `Fin.val`. -/
abbrev upEmbedding (q : ℕ) : (upShape q).Embedding (ComplexShape.up ℕ) :=
  (ComplexShape.embeddingDownNatInitialSegment q).op

instance upEmbedding_isRelIff (q : ℕ) : (upEmbedding q).IsRelIff where
  rel' _ _ h := h

instance upEmbedding_isTruncLE (q : ℕ) : (upEmbedding q).IsTruncLE where
  toIsRelIff := inferInstance
  mem_prev {i j} h := by
    change i + 1 = j.val at h
    exact ⟨⟨i, by omega⟩, rfl⟩

theorem downEmbedding_range (q i : ℕ) :
    i ∈ Set.range (downEmbedding q).f ↔ i ≤ q := by
  constructor
  · rintro ⟨j, rfl⟩
    exact Nat.le_of_lt_succ j.isLt
  · intro h
    exact ⟨⟨i, by omega⟩, rfl⟩

theorem upEmbedding_range (q i : ℕ) :
    i ∈ Set.range (upEmbedding q).f ↔ i ≤ q := downEmbedding_range q i

/-- Initial chain supports increase with the original cutoff. -/
theorem downRangeLE {p q : ℕ} (h : p ≤ q) :
    (downEmbedding p).RangeLE (downEmbedding q) := by
  intro i hi
  exact (downEmbedding_range q i).2 ((downEmbedding_range p i).1 hi |>.trans h)

/-- Initial cochain supports increase with the original cutoff. -/
theorem upRangeLE {p q : ℕ} (h : p ≤ q) :
    (upEmbedding p).RangeLE (upEmbedding q) := downRangeLE h

end ComplexShape.NatInitialInterval
