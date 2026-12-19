/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.BipartiteExtendability
import Mathlib.Tactic.FinCases

namespace BipartiteExtendabilityTest
open SimpleGraph SimpleGraph.Plummer Finset

private abbrev six (x y : Fin 3) := y = x ∨ y = x + 1
private theorem connectedSix : (graph six).Connected := by
  apply ((graph six).connected_iff_exists_forall_reachable).mpr
  refine ⟨Sum.inl 0, ?_⟩
  have step (x y : Fin 3) (h : six x y) : (graph six).Reachable (.inl x) (.inr y) :=
    (show (graph six).Adj (.inl x) (.inr y) from h).reachable
  have l0 : (graph six).Reachable (.inl 0) (.inl 0) := .refl _
  have l1 := (step 0 1 (by decide)).trans (step 1 1 (by decide)).symm
  have l2 := (step 0 0 (by decide)).trans (step 2 0 (by decide)).symm
  intro v; cases v with
  | inl i => fin_cases i <;> assumption
  | inr i =>
    fin_cases i
    · exact step 0 0 (by decide)
    · exact step 0 1 (by decide)
    · exact l1.trans (step 1 2 (by decide))

-- Every individual edge of the six-cycle extends, but some pair does not.
example : Extendible six 1 :=
  (extendible_iff_surplus connectedSix rfl (by decide) (by decide)).mpr
    ((badSets_empty_iff 1).mp (by decide +kernel))
example : ¬ Extendible six 2 := by
  rw [extendible_iff_surplus connectedSix rfl (by decide) (by decide), ← badSets_empty_iff]
  decide +kernel
example : badSets six 2 = {{0}, {1}, {2}} := by decide +kernel
example : Robust six 1 := (surplus_iff_robust rfl (by decide)).mp
  ((badSets_empty_iff 1).mp (by decide +kernel))

-- Pin 0→0 and 1→2. They are disjoint legal edges, but vertex 2 is then
-- stranded. Pinning 0→0 and 1→1 on the very same left domain does extend.
private abbrev dom : Finset (Fin 3) := {0, 1}
private def stuck : ↥dom ↪ Fin 3 := (Function.Embedding.subtype (· ∈ dom)).trans
  (Equiv.swap 1 2).toEmbedding
private def works : ↥dom ↪ Fin 3 := Function.Embedding.subtype (· ∈ dom)
example : pinFailures six dom stuck = {{2}} ∧ pinFailures six dom works = ∅ := by decide +kernel
example : ¬ Extends six dom stuck := by
  rw [extends_iff_no_pinFailures rfl _ _ (by decide +kernel)]; decide +kernel
example : Extends six dom works :=
  (extends_iff_no_pinFailures rfl _ _ (by decide +kernel)).mpr (by decide +kernel)

-- The complete bipartite graph reaches k = n−1. The existence of a perfect
-- matching on its own is not equivalent to this expansion condition.
example : Extendible (fun _ _ : Fin 4 => True) 3 :=
  extendible_of_surplus rfl (by decide) ((badSets_empty_iff 3).mp (by decide +kernel))
example : badSets (fun x y : Fin 3 => x = y) 1 ≠ ∅ := by decide +kernel
-- A disconnected union of edges has every legal partial matching extendible:
-- omitting connectedness from the converse of Plummer's theorem is unsound.
example : Extendible (fun x y : Fin 3 => x = y) 1 := by
  refine ⟨⟨{0}, Function.Embedding.subtype _, by simp, fun _ => rfl⟩, ?_⟩
  intro S f _ h; exact ⟨Equiv.refl _, fun _ => rfl, h⟩

-- In the four-vertex path the unique diagonal perfect matching exists, but the
-- off-diagonal edge 0→1 cannot be kept in any perfect matching.
private abbrev four (x y : Fin 2) := x = y ∨ (x = 0 ∧ y = 1)
private def middle : ↥({0} : Finset (Fin 2)) ↪ Fin 2 :=
  (Function.Embedding.subtype _).trans (Equiv.swap 0 1).toEmbedding
example : Perfect four (Equiv.refl _) := fun _ => Or.inl rfl
example : ¬ Extends four {0} middle := by
  rw [extends_iff_no_pinFailures rfl _ _ (by decide +kernel)]; decide +kernel

-- Every edge touches one of two centers. Despite connectedness and n = 4 on each side,
-- there is no size-three matching: at most one noncentral left label can use the right center.
private abbrev hubs (x y : Fin 4) := x = 0 ∨ y = 0

example : (graph hubs).Connected ∧
    (¬ ∃ (S : Finset (Fin 4)) (f : ↥S ↪ Fin 4), S.card = 3 ∧ ∀ x : S, hubs x (f x)) ∧
    badSets hubs 3 ≠ ∅ := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · apply ((graph hubs).connected_iff_exists_forall_reachable).mpr
    refine ⟨Sum.inl 0, ?_⟩
    intro v
    cases v with
    | inl x =>
      exact (show (graph hubs).Adj (.inl 0) (.inr 0) from Or.inl rfl).reachable.trans
        (show (graph hubs).Adj (.inl x) (.inr 0) from Or.inr rfl).reachable.symm
    | inr y => exact (show (graph hubs).Adj (.inl 0) (.inr y) from Or.inl rfl).reachable
  · rintro ⟨S, f, sz, legal⟩
    have bound : (S.erase 0).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨nx, xs⟩ := mem_erase.mp hx
      obtain ⟨ny, ys⟩ := mem_erase.mp hy
      have ex : f ⟨x, xs⟩ = 0 := (legal ⟨x, xs⟩).resolve_left nx
      have ey : f ⟨y, ys⟩ = 0 := (legal ⟨y, ys⟩).resolve_left ny
      exact congrArg Subtype.val (f.injective (ex.trans ey.symm))
    by_cases m : 0 ∈ S
    · have := card_erase_add_one m; omega
    · rw [erase_eq_of_notMem m, sz] at bound; omega

-- Pinning the only left vertex in K₁,₂ leaves no left obstruction but one uncovered right vertex.
private def pin : ↥(univ : Finset (Fin 1)) ↪ Fin 2 :=
  ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

example : pinFailures (fun (_ : Fin 1) (_ : Fin 2) => True) univ pin = ∅ ∧
    ¬ Extends (fun (_ : Fin 1) (_ : Fin 2) => True) univ pin := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨p, _, _⟩
  have h := Fintype.card_congr p
  simp at h

end BipartiteExtendabilityTest
