/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SplitConnectedDominatingSet.Membership
import Mathlib.Tactic.FinCases

/-!
# CONNECTED DOMINATING SET ON SPLIT GRAPHS membership tests

The verifier that `splitConnectedDominatingSet_mem_NP` provides accepts a bounded certificate for
two yes-instances (a single vertex with no edges and bound `1`, and two vertices joined by an edge
with bound `1`), and rejects every bounded certificate for two isolated vertices with bound `1`,
for two isolated vertices with bound `2` (dominating set exists, but is disconnected), for the
4-cycle with bound `2` (not a split graph), for a malformed bound `0`, for a self-loop, and for a
truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.SplitConnectedDominatingSet.Membership

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SplitConnectedDominatingSet

private abbrev singleton : SplitConnectedDominatingSetInstance := (1, [], 1)
private abbrev edge : SplitConnectedDominatingSetInstance := (2, [(0, 1)], 1)
private abbrev apart : SplitConnectedDominatingSetInstance := (2, [], 1)
private abbrev apart2 : SplitConnectedDominatingSetInstance := (2, [], 2)
private abbrev cycle4 : SplitConnectedDominatingSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2)
private abbrev zeroK : SplitConnectedDominatingSetInstance := (2, [(0, 1)], 0)
private abbrev loopG : SplitConnectedDominatingSetInstance := (2, [(0, 0)], 1)

private theorem accepts_encoding (i : SplitConnectedDominatingSetInstance) :
    splitConnectedDominatingSetDec (bitEncode i) = true ↔
      WellFormed i ∧ SplitConnectedDominatingSetFeasible i := by
  simp [splitConnectedDominatingSetDec, bitDecode_bitEncode]

private theorem connected_single {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.induce (({v} : Finset (Fin n)) : Set (Fin n))).Connected :=
  have : Nonempty (({v} : Finset (Fin n)) : Set (Fin n)) := ⟨⟨v, by simp⟩⟩
  ⟨fun a b => by
    rw [Subtype.ext (show (a : Fin n) = b by
      have ha := a.2; have hb := b.2
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      rw [ha, hb])]⟩

private theorem singleton_yes : splitConnectedDominatingSetDec (bitEncode singleton) = true := by
  rw [accepts_encoding]
  refine ⟨⟨by decide, ⟨∅, Set.pairwise_empty _, fun a _ b _ _ h => by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩, by decide⟩,
    ⟨{⟨0, by decide⟩}, (Finset.card_singleton _).le, fun v => by
      fin_cases v; exact Or.inl (by simp), connected_single _ _⟩⟩

private theorem edge_yes : splitConnectedDominatingSetDec (bitEncode edge) = true := by
  rw [accepts_encoding]
  refine ⟨⟨by decide, ⟨Set.univ, fun a _ b _ hab => ?_, by simp⟩, by decide⟩,
    ⟨{⟨0, by decide⟩}, (Finset.card_singleton _).le, fun v => ?_, connected_single _ _⟩⟩
  · fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  · fin_cases v
    · exact Or.inl (by simp)
    · exact Or.inr ⟨⟨0, by decide⟩, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩

private theorem apart_no : splitConnectedDominatingSetDec (bitEncode apart) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, S, hS, hdom, -⟩
  have : S = Finset.univ := Finset.eq_univ_of_forall fun v => by
    rcases hdom v with hv | ⟨u, -, hu⟩
    · exact hv
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu
  rw [this] at hS
  exact absurd hS (by decide)

private theorem apart2_no : splitConnectedDominatingSetDec (bitEncode apart2) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, S, -, hdom, hconn⟩
  have hS : S = Finset.univ := Finset.eq_univ_of_forall fun v => by
    rcases hdom v with hv | ⟨u, -, hu⟩
    · exact hv
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu
  have h0 : (⟨0, by decide⟩ : Fin 2) ∈ (↑S : Set (Fin 2)) := by simp [hS]
  have h1 : (⟨1, by decide⟩ : Fin 2) ∈ (↑S : Set (Fin 2)) := by simp [hS]
  obtain ⟨walk⟩ := hconn.preconnected ⟨⟨0, by decide⟩, h0⟩ ⟨⟨1, by decide⟩, h1⟩
  cases walk with
  | cons hadj _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hadj

private theorem cycle4_no : splitConnectedDominatingSetDec (bitEncode cycle4) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨⟨-, ⟨C, hcliq, hind⟩, -⟩, -⟩
  have h02 : ¬ (Graph cycle4).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h13 : ¬ (Graph cycle4).Adj ⟨1, by decide⟩ ⟨3, by decide⟩ := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h01 : (Graph cycle4).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph cycle4).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h23 : (Graph cycle4).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h30 : (Graph cycle4).Adj ⟨3, by decide⟩ ⟨0, by decide⟩ := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  by_cases h0 : (⟨0, by decide⟩ : Fin 4) ∈ C
  · have h2 : (⟨2, by decide⟩ : Fin 4) ∉ C := fun h2 =>
      h02 (hcliq h0 h2 (by decide))
    have h1 : (⟨1, by decide⟩ : Fin 4) ∈ C := by
      by_contra h1
      exact hind h1 h2 (by decide) h12
    have h3 : (⟨3, by decide⟩ : Fin 4) ∈ C := by
      by_contra h3
      exact hind h2 h3 (by decide) h23
    exact h13 (hcliq h1 h3 (by decide))
  · have h1 : (⟨1, by decide⟩ : Fin 4) ∈ C := by
      by_contra h1
      exact hind h0 h1 (by decide) h01
    have h3 : (⟨3, by decide⟩ : Fin 4) ∈ C := by
      by_contra h3
      exact hind h3 h0 (by decide) h30
    exact h13 (hcliq h1 h3 (by decide))

private theorem zeroK_no : splitConnectedDominatingSetDec (bitEncode zeroK) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨⟨-, -, hpos⟩, -⟩
  exact absurd hpos (by decide)

private theorem loopG_no : splitConnectedDominatingSetDec (bitEncode loopG) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨⟨h1, -, -⟩, -⟩
  exact absurd h1 (by decide)

private theorem truncated_no : splitConnectedDominatingSetDec [true] = false := by
  have h : bitDecode (α := SplitConnectedDominatingSetInstance) [true] = none := rfl
  simp [splitConnectedDominatingSetDec, h]

/-- The verifier given by `splitConnectedDominatingSet_mem_NP` accepts a bounded certificate for the
yes-instances and rejects every bounded certificate for the no-instances. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ x ∈ [bitEncode singleton, bitEncode edge],
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    ∀ x ∈ [bitEncode apart, bitEncode apart2, bitEncode cycle4, bitEncode zeroK,
        bitEncode loopG, [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := splitConnectedDominatingSet_mem_NP
  refine ⟨p, R, hR, fun x hx => ?_, fun x hx w hw => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (h _).mp singleton_yes
    · exact (h _).mp edge_yes
  · have hno : splitConnectedDominatingSetDec x = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [apart_no, apart2_no, cycle4_no, zeroK_no, loopG_no, truncated_no]
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hno] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.SplitConnectedDominatingSet.Membership
