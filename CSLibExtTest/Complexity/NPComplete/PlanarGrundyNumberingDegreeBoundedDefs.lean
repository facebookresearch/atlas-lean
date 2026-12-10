/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBoundedDefs
import CSLibExt.Computability.Complexity.Karp.Color
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBounded

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphGrundyNumbering.GraphGrundyNumberingInstance) :
    planarGrundyNumberingDegreeBoundedDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphGrundyNumbering.GraphGrundyNumberingFeasible i := by
  simp [planarGrundyNumberingDegreeBoundedDec, bitDecode_bitEncode]

open SimpleGraph (Segment)

/-- A closed segment does not depend on the order of its endpoints. -/
private theorem segment_comm (a b : ℝ × ℝ) : Segment a b = Segment b a := by
  ext p
  constructor <;> rintro ⟨t, h0, h1, hx, hy⟩ <;>
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

/-- An edge-list graph is planar when an injective drawing `f` of its vertices makes the segments
of any two entries of the list meet only in common endpoints. -/
private theorem edgeGraph_isPlanar {n : ℕ} (es : List (ℕ × ℕ)) (f : ℕ → ℝ × ℝ)
    (hinj : ∀ a < n, ∀ b < n, f a = f b → a = b)
    (hes : es.Pairwise fun e e' =>
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2}) :
    (Cslib.Complexity.Karp.edgeGraph n es).IsPlanar := by
  have key : ∀ e ∈ es, ∀ e' ∈ es, e ≠ e' →
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2} := by
    let : Std.Symm fun e e' : ℕ × ℕ =>
        Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
          {f e.1, f e.2} ∩ {f e'.1, f e'.2} :=
      ⟨fun e e' h => by rwa [Set.inter_comm, Set.inter_comm {f e'.1, f e'.2}]⟩
    exact hes.forall
  right
  refine ⟨fun v => f v, fun a b h => Fin.ext (hinj _ a.2 _ b.2 h),
    fun v w h e => h.ne (Fin.ext (hinj _ v.2 _ w.2 e)), ?_⟩
  intro v w x y h₁ h₂ hne
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h₁ h₂
  have hne' : ∀ {a b c d : Fin n}, ({a, b} : Set (Fin n)) ≠ {c, d} →
      ((a : ℕ), (b : ℕ)) ≠ ((c : ℕ), (d : ℕ)) := fun h e => by
    simp only [Prod.mk.injEq] at e
    exact h (by rw [Fin.ext e.1, Fin.ext e.2])
  have h₂' : ({v, w} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm y]
  have h₃' : ({w, v} : Set (Fin n)) ≠ {x, y} := by rwa [Set.pair_comm w]
  have h₄' : ({w, v} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm w, Set.pair_comm y]
  rcases h₁.2 with h₁ | h₁ <;> rcases h₂.2 with h₂ | h₂
  · exact key _ h₁ _ h₂ (hne' hne)
  · simpa only [segment_comm (f y), Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₂')
  · simpa only [segment_comm (f w), Set.pair_comm (f w)] using key _ h₁ _ h₂ (hne' h₃')
  · simpa only [segment_comm (f w), Set.pair_comm (f w), segment_comm (f y),
      Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₄')

/-- Closes a goal about where two drawn segments meet: they are disjoint, or they meet in a
common endpoint. -/
local macro "seg_close" : tactic => `(tactic| first
  | (exfalso; linarith)
  | (refine ⟨?_, ?_⟩ <;> first
      | (left; exact ⟨by linarith, by linarith⟩)
      | (right; exact ⟨by linarith, by linarith⟩)))

/-- When `v` has the single out-neighbour `s`, the Grundy value of `v` is `0` exactly when that
of `s` is not. -/
private theorem grundy_single {n : ℕ} {G : Digraph (Fin n)} {f : Fin n → ℕ} {v s : Fin n}
    (hs : ∀ u, G.Adj v u ↔ u = s) (h : IsLeast (f '' {u | G.Adj v u})ᶜ (f v)) :
    f v = 0 ↔ f s ≠ 0 := by
  have himg : f '' {u | G.Adj v u} = {f s} := by
    ext y
    simp [hs, eq_comm]
  rw [himg] at h
  constructor
  · intro h0 hs0
    exact h.1 (by simp [h0, hs0])
  · intro hne
    have := h.2 (show (0 : ℕ) ∈ ({f s} : Set ℕ)ᶜ by simpa [eq_comm] using hne)
    omega

/-- The value `m` is the least natural number outside the singleton `{k}` when `m` is `1` for
`k = 0` and `0` otherwise. -/
private theorem isLeast_compl_singleton (k : ℕ) :
    IsLeast ({k} : Set ℕ)ᶜ (if k = 0 then 1 else 0) := by
  refine ⟨?_, fun y hy => ?_⟩
  · split_ifs with h
    · simp [h]
    · simpa [eq_comm] using h
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
    split_ifs with h <;> omega

/-- The directed triangle drawn on `(0, 0)`, `(1, 0)` and `(0, 1)`. -/
private theorem dtri_isPlanar : (SimpleGraph.fromRel (GraphGrundyNumbering.Graph
    ((3, [(0, 1), (1, 2), (2,
        0)]) : GraphGrundyNumbering.GraphGrundyNumberingInstance)).Adj).IsPlanar :=
  edgeGraph_isPlanar (n := 3) _ (fun k => [(0, 0), (1, 0), (0, 1)].getD k (0, 0))
    (by
      intro a ha b hb h
      interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h))
    (by
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.Pairwise.nil, and_true]
      and_intros <;> rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩ <;>
        simp at hx hy hx' hy' ⊢ <;>
        seg_close)

/-- A star drawn with its centre `0` at the origin and leaf `k` at `(k, 1)`: segments from the
origin to different points of the line `y = 1` meet only at the origin. -/
private theorem star_isPlanar (m : ℕ) :
    (SimpleGraph.fromRel (GraphGrundyNumbering.Graph
      ((m + 1, (List.range m).map fun k => (0, k + 1)) :
        GraphGrundyNumbering.GraphGrundyNumberingInstance)).Adj).IsPlanar := by
  refine edgeGraph_isPlanar (n := m + 1) _ (fun k => if k = 0 then (0, 0) else ((k : ℝ), 1)) ?_ ?_
  · intro a _ b _ h
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all [Prod.ext_iff]
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {j k} hjk => ?_
    rintro ⟨x, y⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hx hy hx' hy'
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, ↓reduceIte,
      Nat.add_one_ne_zero]
    have hts : t = s := by linarith
    subst hts
    have ht : t = 0 := by
      have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
      nlinarith
    subst ht
    simp at hx hy
    simp [Prod.ext_iff, hx, hy]

/-- In a star with centre `0`, the leaves get `0` and the centre `1`. -/
private theorem star_feasible (m : ℕ) (hm : 0 < m) :
    GraphGrundyNumbering.GraphGrundyNumberingFeasible ((m + 1, (List.range m).map fun k => (0,
        k + 1)) :
      GraphGrundyNumbering.GraphGrundyNumberingInstance) := by
  refine ⟨fun v => if (v : ℕ) = 0 then 1 else 0, fun v => ?_⟩
  have out : ∀ u : Fin (m + 1), (GraphGrundyNumbering.Graph
      ((m + 1, (List.range m).map fun k => (0, k + 1)) :
        GraphGrundyNumbering.GraphGrundyNumberingInstance)).Adj v u ↔
          (v : ℕ) = 0 ∧ (u : ℕ) ≠ 0 := by
    intro u
    simp only [GraphGrundyNumbering.Graph, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨k, -, h1, h2⟩
      exact ⟨h1.symm, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(u : ℕ) - 1, by have := u.isLt; omega, h1.symm, by omega⟩
  by_cases hv : (v : ℕ) = 0
  · have himg : (fun v : Fin (m + 1) => if (v : ℕ) = 0 then 1 else 0) ''
        {u | (GraphGrundyNumbering.Graph ((m + 1, (List.range m).map fun k => (0, k + 1)) :
          GraphGrundyNumbering.GraphGrundyNumberingInstance)).Adj v u} = {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, out, hv, true_and, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        simp [hu]
      · rintro rfl
        exact ⟨⟨1, by omega⟩, by simp, by simp⟩
    rw [himg]
    simpa [hv] using isLeast_compl_singleton 0
  · have himg : (fun v : Fin (m + 1) => if (v : ℕ) = 0 then 1 else 0) ''
        {u | (GraphGrundyNumbering.Graph ((m + 1, (List.range m).map fun k => (0, k + 1)) :
          GraphGrundyNumbering.GraphGrundyNumberingInstance)).Adj v u} = ∅ := by
      ext y
      simp [out, hv]
    rw [himg]
    simp [hv]

/-- The directed triangle has no Grundy numbering: going around it, the values alternate between
`0` and nonzero, which cannot close up after three steps. -/
private theorem dtri_not_feasible : ¬ GraphGrundyNumbering.GraphGrundyNumberingFeasible
    ((3, [(0, 1), (1, 2), (2, 0)]) : GraphGrundyNumbering.GraphGrundyNumberingInstance) := by
  rintro ⟨f, hf⟩
  have out : ∀ v u : Fin 3, (GraphGrundyNumbering.Graph
      ((3, [(0, 1), (1, 2), (2, 0)]) : GraphGrundyNumbering.GraphGrundyNumberingInstance)).Adj v u ↔
        u = v + 1 := by
    intro v u
    simp only [GraphGrundyNumbering.Graph]
    fin_cases v <;> fin_cases u <;> decide
  have h0 := grundy_single ((out 0 ·)) (hf 0)
  have h1 := grundy_single ((out 1 ·)) (hf 1)
  have h2 := grundy_single ((out 2 ·)) (hf 2)
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at h0 h1 h2
  by_cases a : f 0 = 0 <;> by_cases b : f 1 = 0 <;> by_cases c : f 2 = 0 <;> simp_all

/-- The star with one leaf, the arc `0 → 1`, is planar, has small degrees and a Grundy
numbering: accepted. -/
example : planarGrundyNumberingDegreeBoundedDec
    (bitEncode ((2, [(0, 1)]) : GraphGrundyNumbering.GraphGrundyNumberingInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)]) : GraphGrundyNumbering.GraphGrundyNumberingInstance) :=
    ⟨by unfold GraphGrundyNumbering.WellFormed; decide, star_isPlanar 1, by decide⟩
  have hf : GraphGrundyNumbering.GraphGrundyNumberingFeasible ((2, [(0,
      1)]) : GraphGrundyNumbering.GraphGrundyNumberingInstance) :=
    star_feasible 1 one_pos
  simp [planarGrundyNumberingDegreeBoundedDec, bitDecode_bitEncode, hw, hf]

/-- The degree of a vertex counts its arcs: in the directed triangle each vertex has one arc in
and one out. -/
example :
    inDegree ((3, [(0, 1), (1, 2), (2,
        0)]) : GraphGrundyNumbering.GraphGrundyNumberingInstance) 0 = 1 ∧
    outDegree ((3, [(0, 1), (1, 2), (2,
        0)]) : GraphGrundyNumbering.GraphGrundyNumberingInstance) 0 = 1 := by decide

/-- The directed triangle is planar with small degrees but has no Grundy numbering: rejected. -/
example :
    WellFormed ((3, [(0, 1), (1, 2), (2, 0)]) : GraphGrundyNumbering.GraphGrundyNumberingInstance) ∧
    planarGrundyNumberingDegreeBoundedDec
      (bitEncode ((3, [(0, 1), (1, 2), (2,
          0)]) : GraphGrundyNumbering.GraphGrundyNumberingInstance)) = false :=
  ⟨⟨by unfold GraphGrundyNumbering.WellFormed; decide, dtri_isPlanar, by decide⟩,
    by simp [planarGrundyNumberingDegreeBoundedDec, bitDecode_bitEncode, dtri_not_feasible]⟩

/-- A star with three leaves has a Grundy numbering, but its centre has out-degree `3`: it is
malformed. -/
example : GraphGrundyNumbering.GraphGrundyNumberingFeasible
      ((4, (List.range 3).map fun k => (0,
          k + 1)) : GraphGrundyNumbering.GraphGrundyNumberingInstance) ∧
    ¬ WellFormed ((4, (List.range 3).map fun k => (0,
        k + 1)) : GraphGrundyNumbering.GraphGrundyNumberingInstance) :=
  ⟨star_feasible 3 (by decide), fun h => absurd (h.2.2 0).2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : planarGrundyNumberingDegreeBoundedDec [true] = false := by
  have h : bitDecode (α := GraphGrundyNumbering.GraphGrundyNumberingInstance) [true] = none := rfl
  simp [planarGrundyNumberingDegreeBoundedDec, h]

end MetaMathlibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeBounded
