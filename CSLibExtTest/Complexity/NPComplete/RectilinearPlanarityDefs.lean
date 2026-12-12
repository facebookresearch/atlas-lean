/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarityDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : RectilinearPlanarityInstance) :
    rectilinearPlanarityDec (bitEncode i) = true ↔
      WellFormed i ∧ RectilinearPlanarityFeasible i := by
  simp [rectilinearPlanarityDec, bitDecode_bitEncode]

/-- The edge `{0, 1}` joins exactly the two distinct vertices. -/
private theorem edge_adj (es : List (ℕ × ℕ)) (hes : es = [(0, 1)] ∨ es = [(0, 1), (1, 0)])
    (v w : Fin 2) : (Graph (2, es)).Adj v w ↔ v ≠ w := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  rcases hes with rfl | rfl <;> fin_cases v <;> fin_cases w <;> decide

/-- Drawing vertex `0` at `(0, 0)` and vertex `1` at `(1, 0)` draws the edge `{0, 1}`. -/
private theorem edge_feasible (es : List (ℕ × ℕ)) (hes : es = [(0, 1)] ∨ es = [(0, 1), (1, 0)]) :
    RectilinearPlanarityFeasible (2, es) := by
  have key : ∀ v w : Fin 2, (Graph (2, es)).Adj v w → ({v, w} : Set (Fin 2)) = {0, 1} := by
    intro v w h
    rw [edge_adj es hes] at h
    fin_cases v <;> fin_cases w <;> simp_all [Set.pair_comm]
  refine ⟨![(0, 0), (1, 0)], fun a b h => ?_, fun v w _ => Or.inr ?_,
    fun v w x y h₁ h₂ hne => absurd (by rw [key _ _ h₁, key _ _ h₂]) hne, fun v w u h _ => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all
  · fin_cases v <;> fin_cases w <;> simp
  · rw [edge_adj es hes] at h
    fin_cases v <;> fin_cases w <;> fin_cases u <;> simp_all

/-- The decision problem accepts the single edge `{0, 1}`. -/
example : rectilinearPlanarityDec (bitEncode ((2, [(0, 1)]) : RectilinearPlanarityInstance)) =
    true := by
  have hw : WellFormed ((2, [(0, 1)]) : RectilinearPlanarityInstance) := by
    unfold WellFormed; decide
  simp [rectilinearPlanarityDec, bitDecode_bitEncode, hw, edge_feasible _ (Or.inl rfl)]

/-- A point between `c` and `q` on a horizontal line lies on the segment from `c` to `q`. -/
private theorem mem_segment_h (c p q : ℝ × ℝ) (hp : p.2 = c.2) (hq : q.2 = c.2)
    (h : (c.1 < p.1 ∧ p.1 ≤ q.1) ∨ (q.1 ≤ p.1 ∧ p.1 < c.1)) : p ∈ SimpleGraph.Segment c q := by
  have hne : q.1 - c.1 ≠ 0 := by
    intro h0; rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith
  refine ⟨(p.1 - c.1) / (q.1 - c.1), ?_, ?_, by rw [div_mul_cancel₀ _ hne]; ring,
    by rw [hp, hq]; ring⟩
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (div_le_one (by linarith)).2 (by linarith)
    · exact (div_le_one_of_neg (by linarith)).2 (by linarith)

/-- A point between `c` and `q` on a vertical line lies on the segment from `c` to `q`. -/
private theorem mem_segment_v (c p q : ℝ × ℝ) (hp : p.1 = c.1) (hq : q.1 = c.1)
    (h : (c.2 < p.2 ∧ p.2 ≤ q.2) ∨ (q.2 ≤ p.2 ∧ p.2 < c.2)) : p ∈ SimpleGraph.Segment c q := by
  have hne : q.2 - c.2 ≠ 0 := by
    intro h0; rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith
  refine ⟨(p.2 - c.2) / (q.2 - c.2), ?_, ?_, by rw [hp, hq]; ring,
    by rw [div_mul_cancel₀ _ hne]; ring⟩
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (div_le_one (by linarith)).2 (by linarith)
    · exact (div_le_one_of_neg (by linarith)).2 (by linarith)

/-- The star with centre `0` and leaves `1, …, 5`. -/
private abbrev star : RectilinearPlanarityInstance :=
  (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])

/-- Every leaf of the star is adjacent to the centre. -/
private theorem star_adj (a : Fin 6) (ha : a ≠ 0) : (Graph star).Adj 0 a := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases a <;> simp_all

/-- The star with five leaves has no rectilinear drawing: the five edges leave the centre in
only four directions, so two leave in the same direction, and the nearer leaf then lies on the
edge to the farther one. -/
private theorem star_infeasible : ¬ RectilinearPlanarityFeasible star := by
  classical
  rintro ⟨f, hinj, hax, -, hon⟩
  let dir : Fin 6 → Fin 4 := fun a =>
    if (f 0).2 = (f a).2 then (if (f 0).1 < (f a).1 then 0 else 1)
    else (if (f 0).2 < (f a).2 then 2 else 3)
  obtain ⟨k, k', hkk, hd⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin 5 => dir k.succ) (by simp)
  set a := k.succ
  set b := k'.succ
  have ha : a ≠ 0 := Fin.succ_ne_zero k
  have hb : b ≠ 0 := Fin.succ_ne_zero k'
  have hab : a ≠ b := fun h => hkk (Fin.succ_injective _ h)
  have hfa : f a ≠ f 0 := fun h => ha (hinj h)
  have hfb : f b ≠ f 0 := fun h => hb (hinj h)
  have hax_a := hax (star_adj a ha)
  have hax_b := hax (star_adj b hb)
  -- a leaf on the edge from the centre to another leaf is impossible
  have offA : f a ∉ SimpleGraph.Segment (f 0) (f b) := fun hm => by
    rcases hon a (star_adj b hb) hm with h | h
    · exact ha h
    · exact hab h
  have offB : f b ∉ SimpleGraph.Segment (f 0) (f a) := fun hm => by
    rcases hon b (star_adj a ha) hm with h | h
    · exact hb h
    · exact hab.symm h
  simp only [dir] at hd
  by_cases ya : (f 0).2 = (f a).2 <;> by_cases yb : (f 0).2 = (f b).2
  · -- both horizontal
    have xa : (f 0).1 ≠ (f a).1 := fun h => hfa (Prod.ext h.symm ya.symm)
    have xb : (f 0).1 ≠ (f b).1 := fun h => hfb (Prod.ext h.symm yb.symm)
    rw [ite_eq_left ya, ite_eq_left yb] at hd
    by_cases ra : (f 0).1 < (f a).1 <;> by_cases rb : (f 0).1 < (f b).1
    · rcases le_total (f a).1 (f b).1 with h | h
      · exact offA (mem_segment_h _ _ _ ya.symm yb.symm (Or.inl ⟨ra, h⟩))
      · exact offB (mem_segment_h _ _ _ yb.symm ya.symm (Or.inl ⟨rb, h⟩))
    · rw [ite_eq_left ra, ite_eq_right rb] at hd; exact absurd hd (by decide)
    · rw [ite_eq_right ra, ite_eq_left rb] at hd; exact absurd hd (by decide)
    · have ra' : (f a).1 < (f 0).1 := lt_of_le_of_ne (not_lt.1 ra) (Ne.symm xa)
      have rb' : (f b).1 < (f 0).1 := lt_of_le_of_ne (not_lt.1 rb) (Ne.symm xb)
      rcases le_total (f a).1 (f b).1 with h | h
      · exact offB (mem_segment_h _ _ _ yb.symm ya.symm (Or.inr ⟨h, rb'⟩))
      · exact offA (mem_segment_h _ _ _ ya.symm yb.symm (Or.inr ⟨h, ra'⟩))
  · rw [ite_eq_left ya, ite_eq_right yb] at hd
    split_ifs at hd <;> exact absurd hd (by decide)
  · rw [ite_eq_right ya, ite_eq_left yb] at hd
    split_ifs at hd <;> exact absurd hd (by decide)
  · -- both vertical
    have xa : (f 0).1 = (f a).1 := hax_a.resolve_right ya
    have xb : (f 0).1 = (f b).1 := hax_b.resolve_right yb
    rw [ite_eq_right ya, ite_eq_right yb] at hd
    by_cases ra : (f 0).2 < (f a).2 <;> by_cases rb : (f 0).2 < (f b).2
    · rcases le_total (f a).2 (f b).2 with h | h
      · exact offA (mem_segment_v _ _ _ xa.symm xb.symm (Or.inl ⟨ra, h⟩))
      · exact offB (mem_segment_v _ _ _ xb.symm xa.symm (Or.inl ⟨rb, h⟩))
    · rw [ite_eq_left ra, ite_eq_right rb] at hd; exact absurd hd (by decide)
    · rw [ite_eq_right ra, ite_eq_left rb] at hd; exact absurd hd (by decide)
    · have ra' : (f a).2 < (f 0).2 := lt_of_le_of_ne (not_lt.1 ra) (Ne.symm ya)
      have rb' : (f b).2 < (f 0).2 := lt_of_le_of_ne (not_lt.1 rb) (Ne.symm yb)
      rcases le_total (f a).2 (f b).2 with h | h
      · exact offB (mem_segment_v _ _ _ xb.symm xa.symm (Or.inr ⟨h, rb'⟩))
      · exact offA (mem_segment_v _ _ _ xa.symm xb.symm (Or.inr ⟨h, ra'⟩))

/-- The decision problem rejects the well-formed star with five leaves. -/
example : WellFormed star ∧ rectilinearPlanarityDec (bitEncode star) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [rectilinearPlanarityDec, bitDecode_bitEncode, star_infeasible]⟩

/-- An edge listed in both directions is malformed, although its graph is the single edge and has
the same drawing. -/
example : RectilinearPlanarityFeasible (2, [(0, 1), (1, 0)]) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)]) : RectilinearPlanarityInstance) :=
  ⟨edge_feasible _ (Or.inr rfl), by unfold WellFormed; decide⟩

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((1, [(0, 0)]) : RectilinearPlanarityInstance) := by
  unfold WellFormed; decide

/-- An endpoint outside the vertex set is malformed. -/
example : ¬ WellFormed ((2, [(0, 2)]) : RectilinearPlanarityInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : rectilinearPlanarityDec [true] = false := by
  have h : bitDecode (α := RectilinearPlanarityInstance) [true] = none := rfl
  simp [rectilinearPlanarityDec, h]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
