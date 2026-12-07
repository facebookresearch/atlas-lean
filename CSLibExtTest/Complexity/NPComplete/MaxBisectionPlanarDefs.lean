/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxBisectionPlanarDefs
import MathlibExt.Combinatorics.Graph.FiveColorTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.MaxBisectionPlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance)
open SimpleGraph (Segment)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    maxBisectionPlanarDec (bitEncode i) = true ↔ WellFormed i ∧ MaxBisectionFeasible i := by
  simp [maxBisectionPlanarDec, bitDecode_bitEncode]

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

/-- The single edge `0 - 1` is planar. -/
private theorem edge_isPlanar : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => ((k : ℝ), 0))
    (fun a _ b _ h => by simpa using congrArg Prod.fst h) (by simp)

/-- The edges of the complete graph on six vertices. -/
private abbrev k6 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)]

/-- The edge list `k6` gives the complete graph on six vertices. -/
private theorem k6_graph : Cslib.Complexity.Karp.edgeGraph 6 k6 = ⊤ := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The complete graph on six vertices is not planar: by the five color theorem a planar graph
is 5-colorable, but six pairwise adjacent vertices need six colors. -/
private theorem k6_not_isPlanar : ¬ (Cslib.Complexity.Karp.edgeGraph 6 k6).IsPlanar := by
  rw [k6_graph]
  intro h
  obtain ⟨c⟩ := MetaMathlibExt.five_color_theorem _ h
  exact c.colorable.cliqueFree (show 5 < 6 by decide) Finset.univ
    ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- The side `{0}` of the single edge is a bisection crossed by its edge. -/
private theorem edge_feasible (K : ℕ) (hK : K ≤ 1) :
    MaxBisectionFeasible ((2, [(0, 1)], K) : MaxCutInstance) :=
  ⟨{0}, by simp, by simp, [(0, 1)], List.Sublist.refl _, by simpa using hK, by decide⟩

/-- The single edge with bound `1` is planar and well formed, and the decision problem accepts
it. -/
example : maxBisectionPlanarDec (bitEncode ((2, [(0, 1)], 1) : MaxCutInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : MaxCutInstance) :=
    ⟨by unfold MaxCut.WellFormed; decide, edge_isPlanar, by decide⟩
  simp [maxBisectionPlanarDec, bitDecode_bitEncode, hw, edge_feasible 1 le_rfl]

/-- A graph with one edge has no cut of two edges, so the bound `2` is infeasible. -/
private theorem edge_not_feasible_two :
    ¬ MaxBisectionFeasible ((2, [(0, 1)], 2) : MaxCutInstance) := by
  rintro ⟨S, -, -, cut, hs, hlen, -⟩
  have := hs.length_le
  simp only [List.length_cons, List.length_nil] at this hlen
  omega

/-- The single edge with bound `2` is well formed but rejected. -/
example : WellFormed ((2, [(0, 1)], 2) : MaxCutInstance) ∧
    maxBisectionPlanarDec (bitEncode ((2, [(0, 1)], 2) : MaxCutInstance)) = false :=
  ⟨⟨by unfold MaxCut.WellFormed; decide, edge_isPlanar, by decide⟩, by
    simp [maxBisectionPlanarDec, bitDecode_bitEncode, edge_not_feasible_two]⟩

/-- The star with centre `0` and leaves `1, 2, 3`. -/
private abbrev star : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3)]

/-- A bisection of the star has two vertices on each side, so it cuts at most two of its three
edges, although the cut `{0}` crosses all three: the balance condition matters. -/
example : MaxCut.MaxCutFeasible ((4, star, 3) : MaxCutInstance) ∧
    ¬ MaxBisectionFeasible ((4, star, 3) : MaxCutInstance) := by
  refine ⟨⟨{0}, by decide, star, List.Sublist.refl _, le_rfl, by decide⟩, ?_⟩
  rintro ⟨S, hS, hcard, cut, hsub, hlen, hcross⟩
  have hc : cut = star := hsub.eq_of_length (le_antisymm hsub.length_le hlen)
  subst hc
  have h1 := hcross (0, 1) (by simp)
  have h2 := hcross (0, 2) (by simp)
  have h3 := hcross (0, 3) (by simp)
  change S.card = 2 at hcard
  by_cases h0 : 0 ∈ S
  · have hsub' : S ⊆ {0} := fun v hv => by
      have hv4 : v < 4 := hS v hv
      rw [Finset.mem_singleton]
      interval_cases v <;> simp_all
    have := Finset.card_le_card hsub'
    simp only [Finset.card_singleton] at this
    omega
  · have hsub' : ({1, 2, 3} : Finset ℕ) ⊆ S := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp_all
    have := Finset.card_le_card hsub'
    rw [show ({1, 2, 3} : Finset ℕ).card = 3 by decide] at this
    omega

/-- The bound must be positive: the bound `0` is feasible but malformed. -/
example : MaxBisectionFeasible ((2, [(0, 1)], 0) : MaxCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : MaxCutInstance) :=
  ⟨edge_feasible 0 (by decide), fun h => absurd h.2.2 (by decide)⟩

/-- The complete graph on six vertices has a bisection crossed by an edge, but it is not planar:
the decision problem rejects it. -/
example : MaxBisectionFeasible ((6, k6, 1) : MaxCutInstance) ∧
    maxBisectionPlanarDec (bitEncode ((6, k6, 1) : MaxCutInstance)) = false := by
  have h : ¬ WellFormed ((6, k6, 1) : MaxCutInstance) := fun h => k6_not_isPlanar h.2.1
  exact ⟨⟨{0, 1, 2}, by decide, by decide, [(0, 3)], by decide, le_rfl, by decide⟩,
    by simp [maxBisectionPlanarDec, bitDecode_bitEncode, h]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : maxBisectionPlanarDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [maxBisectionPlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaxBisectionPlanar
