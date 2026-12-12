/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ListScalingCounterexample
import MathlibExt.Combinatorics.SimpleGraph.ListColoring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.NormNum

/-!
# Tests for list-coloring scaling

A common palette does allow doubling, including on the graph that fails for arbitrary
lists. On one edge, two colors per vertex require four colors in the worst case.
-/

open Finset MathlibExt.GraphTheory.ChoosabilityScalingErdosProblem632Wanted
open MathlibExt.GraphTheory.ListScaling

-- On a graph colorable from four-element lists, first use a uniform four-color palette,
-- then double each selected color to a private pair in the common eight-color palette.
private theorem common_double {V : Type*} {G : SimpleGraph V} (hG : IsChoosable G 4 1) :
    ∃ S : V → Finset ℕ, (∀ v, S v ⊆ range 8 ∧ (S v).card = 2) ∧
      ∀ u v, G.Adj u v → Disjoint (S u) (S v) := by
  classical
  obtain ⟨T, hT, adj⟩ := hG (fun _ ↦ range 4) (fun _ ↦ card_range _)
  choose c eq using fun v ↦ card_eq_one.mp (hT v).2
  have mem (v) : c v ∈ T v := eq v ▸ mem_singleton_self _
  have bound (v) : c v < 4 := mem_range.mp ((hT v).1 (mem v))
  refine ⟨fun v ↦ {2 * c v, 2 * c v + 1}, ?_, ?_⟩
  · intro v; refine ⟨?_, by simp⟩; intro j hj
    rcases (show j = 2 * c v ∨ j = 2 * c v + 1 by simpa using hj) with rfl | rfl <;>
      apply mem_range.mpr <;> have := bound v <;> omega
  · intro u v uv; apply disjoint_left.mpr; intro j hj hk
    have ne : c u ≠ c v := fun e ↦ disjoint_left.mp (adj _ _ uv) (mem u) (e ▸ mem v)
    simp only [mem_insert, mem_singleton] at hj hk; omega

-- The failure really depends on individually assigned lists, not on multicoloring itself.
example : ∃ n, ∃ G : SimpleGraph (Fin n), (¬ IsChoosable G 8 2) ∧
    ∃ S : Fin n → Finset ℕ, (∀ v, S v ⊆ range 8 ∧ (S v).card = 2) ∧
      ∀ u v, G.Adj u v → Disjoint (S u) (S v) := by
  obtain ⟨n, G, one, two⟩ := exists_choosable_not_double 4 le_rfl
  exact ⟨n, G, two, common_double one⟩

-- The construction also works at a larger parameter, not just at four.
example : ∃ n, ∃ G : SimpleGraph (Fin n), IsChoosable G 5 1 ∧ ¬ IsChoosable G 10 2 :=
  exists_choosable_not_double 5 (by decide)

-- Two arbitrary four-element lists at the endpoints always allow disjoint pairs.
example : IsChoosable (⊤ : SimpleGraph Bool) 4 2 := by
  intro L hL
  obtain ⟨A, hA, na⟩ := exists_subset_card_eq (s := L false) (n := 2) (by rw [hL]; decide)
  have size := le_card_sdiff A (L true); rw [hL, na] at size
  obtain ⟨B, hB, nb⟩ := exists_subset_card_eq size
  let f : Bool → Finset ℕ := fun b ↦ if b then B else A
  have dis : Disjoint B A := disjoint_left.mpr (fun x hx ↦ (mem_sdiff.mp (hB hx)).2)
  refine ⟨f, ?_, ?_⟩
  · intro b; cases b
    · exact ⟨hA, na⟩
    · exact ⟨fun x hx ↦ (mem_sdiff.mp (hB hx)).1, nb⟩
  · intro u v uv; cases u <;> cases v <;> first | exact (uv.ne rfl).elim | exact dis | exact dis.symm

-- Identical three-element lists at the two ends do not suffice for two colors apiece.
example : ¬ IsChoosable (⊤ : SimpleGraph Bool) 3 2 := by
  intro h
  obtain ⟨S, hS, adj⟩ := h (fun _ ↦ range 3) (fun _ ↦ card_range _)
  have bound := card_le_card (union_subset (hS false).1 (hS true).1)
  rw [card_union_of_disjoint (adj false true (by decide)), (hS false).2, (hS true).2,
    card_range] at bound
  omega

-- Exact sizes and natural colors are sufficient even for lists in an arbitrary palette:
-- trim the lists to size a, then encode their finite union by natural numbers.
private theorem single_iff_listColorable {V : Type*} [Finite V] (G : SimpleGraph V) (a : ℕ) :
    IsChoosable G a 1 ↔ G.IsListColorable a := by
  classical
  let := Fintype.ofFinite V
  constructor
  · intro h C _ L hL
    choose T hsub hcard using fun v ↦ exists_subset_card_eq (hL v)
    let U := univ.biUnion T
    have inc (v : V) : T v ⊆ U := subset_biUnion_of_mem T (mem_univ v)
    let enc (c : C) := if h : c ∈ U then ((Fintype.equivFin (↥U)) ⟨c, h⟩).val else 0
    have inj : Set.InjOn enc (↑U : Set C) := by
      intro c hc d hd eq
      simp only [enc, dite_eq_left (show c ∈ U from hc), dite_eq_left (show d ∈ U from hd)] at eq
      exact congrArg Subtype.val ((Fintype.equivFin (↥U)).injective (Fin.ext eq))
    obtain ⟨S, hs, hadj⟩ := h (fun v ↦ (T v).image enc) (fun v ↦
      (card_image_of_injOn (inj.mono (show (↑(T v) : Set C) ⊆ ↑U from inc v))).trans (hcard v))
    choose c hc using fun v ↦ card_eq_one.mp (hs v).2
    have mem (v) : c v ∈ S v := hc v ▸ mem_singleton_self _
    choose f hf henc using fun v ↦ mem_image.mp ((hs v).1 (mem v))
    refine ⟨SimpleGraph.Coloring.mk f (fun {v w} vw eq ↦ ?_), fun v ↦ hsub v (hf v)⟩
    have eqc : c v = c w := (henc v).symm.trans ((congrArg enc eq).trans (henc w))
    exact disjoint_left.mp (hadj v w vw) (mem v) (eqc ▸ mem w)
  · intro h L hL
    obtain ⟨f, hf⟩ := h ℕ L (fun v ↦ (hL v).ge)
    exact ⟨fun v ↦ {f v}, fun v ↦ ⟨singleton_subset_iff.mpr (hf v), card_singleton _⟩,
      fun _ _ e ↦ disjoint_singleton.mpr (f.valid e)⟩

example (a : ℕ) (ha : 4 ≤ a) : ∃ n, ∃ G : SimpleGraph (Fin n),
    G.IsListColorable a ∧ ¬ IsChoosable G (2 * a) 2 := by
  obtain ⟨n, G, h, bad⟩ := exists_choosable_not_double a ha
  exact ⟨n, G, (single_iff_listColorable G a).mp h, bad⟩
