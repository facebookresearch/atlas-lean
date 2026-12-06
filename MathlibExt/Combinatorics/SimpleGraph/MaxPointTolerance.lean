/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Antichain

/-!
# Ordering conditions for point-interval graphs

A max-point-tolerance representation assigns to every vertex a closed real interval and a point in
it. Distinct vertices are adjacent when each point lies in the other vertex's interval. For a proper
representation, the set of intervals is an antichain under inclusion. This permits identical
intervals at different vertices.

The four ordering lemmas use increasing points and give the three-point, both five-point, and
six-point conditions of Sanchita Paul's *On characterizing proper max-point-tolerance graphs*,
arXiv:2002.01349v2, Lemma 3.11. The proofs are promoted from an earlier FormalizedPapers
formalization in `FormalizedPapers.Combinatorics.Paul2020.MaxPointTolerance.ProperOrdering`.
-/

@[expose] public section

open Set

namespace SimpleGraph

/-- The graph in which distinct vertices are adjacent when their points lie in each other's
closed intervals. Each interval at `v` is `Set.Icc (a v) (b v)`, with point `p v`. -/
def pointIntervalGraph {V : Type*} (a b p : V → ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ p u ∈ Icc (a v) (b v) ∧ p v ∈ Icc (a u) (b u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Edges of a point-interval graph are precisely the pairs of distinct vertices with mutual
point membership. -/
@[simp] theorem pointIntervalGraph_adj_iff {V : Type*} {a b p : V → ℝ} {u v : V} :
    (pointIntervalGraph a b p).Adj u v ↔
      u ≠ v ∧ p u ∈ Icc (a v) (b v) ∧ p v ∈ Icc (a u) (b u) :=
  Iff.rfl

/-- For increasing points that lie in their own intervals, adjacency is determined by the left
endpoint of the later interval and the right endpoint of the earlier interval. -/
theorem pointIntervalGraph_adj_iff_of_lt {V : Type*} {a b p : V → ℝ}
    (hp : ∀ v, p v ∈ Icc (a v) (b v)) {u v : V} (huv : p u < p v) :
    (pointIntervalGraph a b p).Adj u v ↔ a v ≤ p u ∧ p v ≤ b u := by
  rw [pointIntervalGraph_adj_iff]
  exact ⟨fun h ↦ ⟨h.2.1.1, h.2.2.2⟩,
    fun ⟨ha, hb⟩ ↦ ⟨ne_of_apply_ne p huv.ne, ⟨ha, huv.le.trans (hp v).2⟩,
      ⟨(hp u).1.trans huv.le, hb⟩⟩⟩

private theorem endpoint_lt_iff {V : Type*} {a b p : V → ℝ}
    (hp : ∀ v, p v ∈ Icc (a v) (b v))
    (hproper : IsAntichain (· ⊆ ·) (range fun v ↦ Icc (a v) (b v))) {u v : V} :
    a u < a v ↔ b u < b v := by
  constructor
  · intro ha
    by_contra hb
    exact hproper.not_lt (mem_range_self v) (mem_range_self u)
      (Icc_ssubset_Icc_left ((hp u).1.trans (hp u).2) ha (le_of_not_gt hb))
  · intro hb
    by_contra ha
    exact hproper.not_lt (mem_range_self u) (mem_range_self v)
      (Icc_ssubset_Icc_right ((hp v).1.trans (hp v).2) (le_of_not_gt ha) hb)

/-- Three-point condition for a proper representation: every point lies in its own interval,
no interval properly contains another, and the points satisfy `p u < p v < p w`. If the two outer
vertices are adjacent, the middle vertex is adjacent to at least one of them. -/
theorem pointIntervalGraph_adj_or_adj_of_spanning_edge
    {V : Type*} {a b p : V → ℝ}
    (hp : ∀ v, p v ∈ Icc (a v) (b v))
    (hproper : IsAntichain (· ⊆ ·) (range fun v ↦ Icc (a v) (b v)))
    {u v w : V} (huv : p u < p v) (hvw : p v < p w)
    (huw : (pointIntervalGraph a b p).Adj u w) :
    (pointIntervalGraph a b p).Adj u v ∨ (pointIntervalGraph a b p).Adj v w := by
  obtain ⟨ha, hb⟩ := (pointIntervalGraph_adj_iff_of_lt hp (huv.trans hvw)).mp huw
  by_cases hv : a v ≤ p u
  · exact Or.inl ((pointIntervalGraph_adj_iff_of_lt hp huv).mpr ⟨hv, hvw.le.trans hb⟩)
  · have hbwv := (endpoint_lt_iff hp hproper).mp (ha.trans_lt (lt_of_not_ge hv))
    exact Or.inr ((pointIntervalGraph_adj_iff_of_lt hp hvw).mpr
      ⟨ha.trans huv.le, (hp w).2.trans hbwv.le⟩)

/-- Five-point condition for crossing edges in a proper representation: every point lies in
its own interval, no interval properly contains another, and the points are strictly ordered
`p v₁ < p v₂ < p v₃ < p v₄ < p v₅`. If vertices 1 and 4 are adjacent, 2 and 5 are
adjacent, and one of the outer consecutive pairs is adjacent, vertex 3 is adjacent to 1 or 5. -/
theorem pointIntervalGraph_adj_or_adj_of_crossing_edges
    {V : Type*} {a b p : V → ℝ}
    (hp : ∀ v, p v ∈ Icc (a v) (b v))
    (hproper : IsAntichain (· ⊆ ·) (range fun v ↦ Icc (a v) (b v)))
    {v₁ v₂ v₃ v₄ v₅ : V}
    (h₁₂ : p v₁ < p v₂) (h₂₃ : p v₂ < p v₃) (h₃₄ : p v₃ < p v₄) (h₄₅ : p v₄ < p v₅)
    (h₁₄ : (pointIntervalGraph a b p).Adj v₁ v₄) (h₂₅ : (pointIntervalGraph a b p).Adj v₂ v₅)
    (hedge : (pointIntervalGraph a b p).Adj v₁ v₂ ∨ (pointIntervalGraph a b p).Adj v₄ v₅) :
    (pointIntervalGraph a b p).Adj v₁ v₃ ∨ (pointIntervalGraph a b p).Adj v₃ v₅ := by
  obtain ⟨ha₄, hb₁⟩ := (pointIntervalGraph_adj_iff_of_lt hp (h₁₂.trans (h₂₃.trans h₃₄))).mp h₁₄
  obtain ⟨ha₅, hb₂⟩ := (pointIntervalGraph_adj_iff_of_lt hp (h₂₃.trans (h₃₄.trans h₄₅))).mp h₂₅
  by_cases ha₃ : a v₃ ≤ p v₁
  · exact Or.inl ((pointIntervalGraph_adj_iff_of_lt hp (h₁₂.trans h₂₃)).mpr
      ⟨ha₃, h₃₄.le.trans hb₁⟩)
  · refine Or.inr ((pointIntervalGraph_adj_iff_of_lt hp (h₃₄.trans h₄₅)).mpr
      ⟨ha₅.trans h₂₃.le, ?_⟩)
    rcases hedge with h | h
    · have ha₂ := ((pointIntervalGraph_adj_iff_of_lt hp h₁₂).mp h).1
      have hright := (endpoint_lt_iff hp hproper).mp (ha₂.trans_lt (lt_of_not_ge ha₃))
      exact hb₂.trans hright.le
    · have hb₄ := ((pointIntervalGraph_adj_iff_of_lt hp h₄₅).mp h).2
      have hright := (endpoint_lt_iff hp hproper).mp (ha₄.trans_lt (lt_of_not_ge ha₃))
      exact hb₄.trans hright.le

/-- Five-point condition for a two-edge path through vertex 3 in a proper representation:
every point lies in its own interval, no interval properly contains another, and the points are
strictly ordered `p v₁ < p v₂ < p v₃ < p v₄ < p v₅`. If 1 is adjacent to 3 and 3 is
adjacent to 5, at least one of the pairs 1–2, 2–4, and 4–5 is adjacent. -/
theorem pointIntervalGraph_adj_or_adj_or_adj_of_two_step
    {V : Type*} {a b p : V → ℝ}
    (hp : ∀ v, p v ∈ Icc (a v) (b v))
    (hproper : IsAntichain (· ⊆ ·) (range fun v ↦ Icc (a v) (b v)))
    {v₁ v₂ v₃ v₄ v₅ : V}
    (h₁₂ : p v₁ < p v₂) (h₂₃ : p v₂ < p v₃) (h₃₄ : p v₃ < p v₄) (h₄₅ : p v₄ < p v₅)
    (h₁₃ : (pointIntervalGraph a b p).Adj v₁ v₃) (h₃₅ : (pointIntervalGraph a b p).Adj v₃ v₅) :
    (pointIntervalGraph a b p).Adj v₁ v₂ ∨ (pointIntervalGraph a b p).Adj v₂ v₄ ∨
      (pointIntervalGraph a b p).Adj v₄ v₅ := by
  obtain ⟨ha₃, hb₁⟩ := (pointIntervalGraph_adj_iff_of_lt hp (h₁₂.trans h₂₃)).mp h₁₃
  obtain ⟨ha₅, hb₃⟩ := (pointIntervalGraph_adj_iff_of_lt hp (h₃₄.trans h₄₅)).mp h₃₅
  by_cases ha₂ : a v₂ ≤ p v₁
  · exact Or.inl ((pointIntervalGraph_adj_iff_of_lt hp h₁₂).mpr ⟨ha₂, h₂₃.le.trans hb₁⟩)
  · by_cases hb₄ : p v₅ ≤ b v₄
    · exact Or.inr (Or.inr ((pointIntervalGraph_adj_iff_of_lt hp h₄₅).mpr
        ⟨ha₅.trans h₃₄.le, hb₄⟩))
    · have hright := (endpoint_lt_iff hp hproper).mp (ha₃.trans_lt (lt_of_not_ge ha₂))
      have hleft := (endpoint_lt_iff hp hproper).mpr ((lt_of_not_ge hb₄).trans_le hb₃)
      exact Or.inr (Or.inl ((pointIntervalGraph_adj_iff_of_lt hp (h₂₃.trans h₃₄)).mpr
        ⟨hleft.le.trans (ha₃.trans h₁₂.le), h₄₅.le.trans (hb₃.trans hright.le)⟩))

/-- Six-point condition for a proper representation: every point lies in its own interval and
no interval properly contains another, with `p v₁ < p v₂ < p v₅ < p v₆` and both
intermediate points strictly between points 2 and 5. The two-edge paths 1–j–5 and 2–k–6
force an edge in one
of the pairs 1–2, 2–5, and 5–6. The intermediate vertices may coincide. -/
theorem pointIntervalGraph_adj_or_adj_or_adj_of_overlapping_two_steps
    {V : Type*} {a b p : V → ℝ}
    (hp : ∀ v, p v ∈ Icc (a v) (b v))
    (hproper : IsAntichain (· ⊆ ·) (range fun v ↦ Icc (a v) (b v)))
    {v₁ v₂ vj vk v₅ v₆ : V}
    (h₁₂ : p v₁ < p v₂) (h₂j : p v₂ < p vj) (hj₅ : p vj < p v₅)
    (h₂k : p v₂ < p vk) (hk₅ : p vk < p v₅) (h₅₆ : p v₅ < p v₆)
    (h₁j : (pointIntervalGraph a b p).Adj v₁ vj) (hj₅edge : (pointIntervalGraph a b p).Adj vj v₅)
    (h₂kedge : (pointIntervalGraph a b p).Adj v₂ vk) (hk₆ : (pointIntervalGraph a b p).Adj vk v₆) :
    (pointIntervalGraph a b p).Adj v₁ v₂ ∨ (pointIntervalGraph a b p).Adj v₂ v₅ ∨
      (pointIntervalGraph a b p).Adj v₅ v₆ := by
  obtain ⟨haj, hb₁⟩ := (pointIntervalGraph_adj_iff_of_lt hp (h₁₂.trans h₂j)).mp h₁j
  have hbj := ((pointIntervalGraph_adj_iff_of_lt hp hj₅).mp hj₅edge).2
  have hak := ((pointIntervalGraph_adj_iff_of_lt hp h₂k).mp h₂kedge).1
  obtain ⟨ha₆, hbk⟩ := (pointIntervalGraph_adj_iff_of_lt hp (hk₅.trans h₅₆)).mp hk₆
  by_cases ha₂ : a v₂ ≤ p v₁
  · exact Or.inl ((pointIntervalGraph_adj_iff_of_lt hp h₁₂).mpr ⟨ha₂, h₂j.le.trans hb₁⟩)
  · by_cases hb₅ : p v₆ ≤ b v₅
    · exact Or.inr (Or.inr ((pointIntervalGraph_adj_iff_of_lt hp h₅₆).mpr
        ⟨ha₆.trans hk₅.le, hb₅⟩))
    · have hright := (endpoint_lt_iff hp hproper).mp (haj.trans_lt (lt_of_not_ge ha₂))
      have hleft := (endpoint_lt_iff hp hproper).mpr ((lt_of_not_ge hb₅).trans_le hbk)
      exact Or.inr (Or.inl ((pointIntervalGraph_adj_iff_of_lt hp (h₂k.trans hk₅)).mpr
        ⟨hleft.le.trans hak, hbj.trans hright.le⟩))

end SimpleGraph
