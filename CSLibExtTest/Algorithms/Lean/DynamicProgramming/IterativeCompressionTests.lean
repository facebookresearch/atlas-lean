/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.IterativeCompression
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Regression tests for iterative compression

Use explicit compression oracles on an empty graph, a triangle and a path. Check the expected
outcomes independently using the chromatic number of complete graphs and a bicoloring of the path.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.IterativeCompression

open Finset SimpleGraph

private theorem bipartite_closed {V W : Type} {H : SimpleGraph V} {J : SimpleGraph W}
    (f : H ↪g J) (h : J.IsBipartite) : H.IsBipartite :=
  Colorable.of_hom f.toHom h

private theorem triangle_induced_bipartite (S : Finset (Fin 3)) :
    ((⊤ : SimpleGraph (Fin 3)).induce (↑S : Set (Fin 3))).IsBipartite ↔ S.card ≤ 2 := by
  rw [← chromaticNumber_le_two_iff_isBipartite, induce_top, chromaticNumber_top_eq_enat_card,
    ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
  norm_cast

-- With no deletion, the triangle needs three colors.
private theorem triangle_no_zero :
    ¬ ∃ X : Finset (Fin 3), X.card ≤ 0 ∧
      ((⊤ : SimpleGraph (Fin 3)).induce (↑Xᶜ : Set (Fin 3))).IsBipartite := by
  rintro ⟨X, hX, hB⟩
  have h := triangle_induced_bipartite Xᶜ |>.mp hB
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hX)] at h
  simp at h

-- Removing vertex zero leaves two vertices, so this is a budget-one solution.
example : ({0} : Finset (Fin 3)).card ≤ 1 ∧
    ((⊤ : SimpleGraph (Fin 3)).induce (↑({0} : Finset (Fin 3))ᶜ : Set (Fin 3))).IsBipartite :=
  ⟨by decide, (triangle_induced_bipartite _).mpr (by decide)⟩

-- At positive budget retain zero in the deletion set whenever it is available. This forces
-- successful compression also on the full three-vertex prefix at budget one.
private def triangleCompress (k : ℕ) (P _X : Finset (Fin 3)) : Option (Finset (Fin 3)) :=
  if k = 0 then
    if P.card ≤ 2 then some ∅ else none
  else if 0 ∈ P then some {0} else some ∅

private theorem triangleCompress_spec (k : ℕ) (P X : Finset (Fin 3)) :
    (triangleCompress k P X).elim
      (¬ ∃ Y : Finset (Fin 3), Y ⊆ P ∧ Y.card ≤ k ∧
        ((⊤ : SimpleGraph (Fin 3)).induce (↑(P \ Y) : Set (Fin 3))).IsBipartite)
      (fun Y => Y ⊆ P ∧ Y.card ≤ k ∧
        ((⊤ : SimpleGraph (Fin 3)).induce (↑(P \ Y) : Set (Fin 3))).IsBipartite) := by
  by_cases hk : k = 0
  · subst k
    by_cases hP : P.card ≤ 2
    · rw [triangleCompress, ite_eq_left rfl, ite_eq_left hP, Option.elim_some, sdiff_empty]
      exact ⟨empty_subset _, Nat.zero_le _, (triangle_induced_bipartite P).mpr hP⟩
    · have hmax : P.card ≤ 3 := by simpa using card_le_univ P
      have hfull := eq_univ_of_card P (by simpa using (show P.card = 3 by omega))
      subst P
      simpa [triangleCompress, hP, ← compl_eq_univ_sdiff] using triangle_no_zero
  · by_cases hP : (0 : Fin 3) ∈ P
    · have hsub : P \ {0} ⊆ ({0} : Finset (Fin 3))ᶜ := by
        rw [compl_eq_univ_sdiff]
        exact sdiff_subset_sdiff_left _ (subset_univ _)
      rw [triangleCompress, ite_eq_right hk, ite_eq_left hP]
      exact ⟨singleton_subset_iff.mpr hP, by simpa using Nat.one_le_iff_ne_zero.mpr hk,
        (triangle_induced_bipartite _).mpr ((card_le_card hsub).trans (by decide))⟩
    · have hsub : P ⊆ ({0} : Finset (Fin 3))ᶜ := by
        intro x hx
        simpa using fun h : x = 0 => hP (h ▸ hx)
      have hcard : P.card ≤ 2 := (card_le_card hsub).trans (by decide)
      rw [triangleCompress, ite_eq_right hk, ite_eq_right hP, Option.elim_some, sdiff_empty]
      exact ⟨empty_subset _, Nat.zero_le _, (triangle_induced_bipartite P).mpr hcard⟩

private def triangleResult (k : ℕ) :=
  iterativeCompression (fun H => H.IsBipartite) (⊤ : SimpleGraph (Fin 3)) k
    (Colorable.of_isEmpty 2) bipartite_closed (triangleCompress k)
    (fun P X _ _ _ _ => triangleCompress_spec k P X)

example : (triangleResult 0).val = none := by
  unfold triangleResult
  rw [iterativeCompression_val]
  decide

example : (triangleResult 1).val = some {0} := by
  unfold triangleResult
  rw [iterativeCompression_val]
  decide

private theorem path_prefix_bipartite (S : Finset (Fin 3)) :
    ((pathGraph 3).induce (↑S : Set (Fin 3))).IsBipartite :=
  Colorable.of_hom (Hom.comap Subtype.val _) (IsBipartite.pathGraph 3)

-- On the path the empty deletion set meets the budget even at the full prefix.
example : (∅ : Finset (Fin 3)).card ≤ 0 ∧
    ((pathGraph 3).induce (↑(∅ : Finset (Fin 3))ᶜ : Set (Fin 3))).IsBipartite :=
  ⟨by decide, path_prefix_bipartite _⟩

private def pathCompress (P _X : Finset (Fin 3)) : Option (Finset (Fin 3)) :=
  if 0 ∈ P then some ∅ else none

-- This compressor reports failure on the non-prefix `{1}`, even though deleting nothing works.
example : pathCompress {1} {1} = none ∧
    ((pathGraph 3).induce (↑({1} : Finset (Fin 3)) : Set (Fin 3))).IsBipartite :=
  ⟨by decide, path_prefix_bipartite {1}⟩

example : (iterativeCompression (fun H => H.IsBipartite) (pathGraph 3) 0
      (Colorable.of_isEmpty 2) bipartite_closed pathCompress
      (by
        intro P X hprefix hX hcard _
        have hz : (0 : Fin 3) ∈ P := by
          obtain ⟨i, rfl⟩ := hprefix
          cases i with
          | zero =>
            have h := card_le_card hX
            simp [hcard] at h
          | succ i =>
            have horder : List.finRange 3 = [0, 1, 2] := by decide
            rw [horder]
            simp
        rw [pathCompress, ite_eq_left hz, Option.elim_some, sdiff_empty]
        exact ⟨empty_subset _, by rw [card_empty], path_prefix_bipartite P⟩)).val = some ∅ := by
  rw [iterativeCompression_val]
  decide

-- On the empty graph the oracle is never called; a size-one seed cannot exist.
example : (iterativeCompression (fun H => H.IsBipartite) (⊥ : SimpleGraph (Fin 0)) 0
      (Colorable.of_isEmpty 2) bipartite_closed (fun _ _ => none)
      (fun _ X _ _ h _ => False.elim (by simp [Subsingleton.elim X ∅] at h))).val = some ∅ := by
  rw [iterativeCompression_val]
  decide

end Cslib.Algorithms.Lean.IterativeCompression
