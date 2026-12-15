/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCornerInventory

/-!
# Counting graph occurrences in the preserved raw name table

Each raw name in the prepared formula has a unique compact position. Converting the
formula to graph corner indices keeps its order. Therefore counting a raw encoded name
in that table gives exactly the occurrence count of the corresponding graph variable.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Logic.LegacyPL Computability
open Cslib.Complexity.PolynomialEncoding.StackWords

/-- Every raw literal in a flattened formula names an occurring variable. -/
theorem mem_occurringVars_of_flatten {φ : CNF} {l : ℕ × Bool} (hl : l ∈ φ.flatten) :
    l.1 ∈ occurringVars φ := by
  obtain ⟨c, hc, hmem⟩ := List.mem_flatten.mp hl
  exact mem_occurringVars hc hmem

/-- Compact renaming maps the flattened literal list without changing its order. -/
theorem compactFormula_flatten (φ : CNF) :
    (compactFormula φ).flatten = φ.flatten.map (compactLiteral (occurringVars φ)) := by
  let ren := compactLiteral (occurringVars φ)
  have h (cs : CNF) : (cs.map (List.map ren)).flatten = cs.flatten.map ren := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
  exact h φ

/-- The raw name table follows the exact flattened literal order. -/
theorem occurrenceWords_eq (φ : CNF) : occurrenceWords φ =
    (φ.flatten.map Prod.fst).map encodeNat := by
  have h (cs : CNF) : cs.flatMap (List.map Prod.fst) = cs.flatten.map Prod.fst := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.flatten_cons, List.map_append, ih]
  unfold occurrenceWords
  rw [h φ]

private theorem compactName_eq_iff {φ : CNF} {a b : ℕ} (ha : a ∈ occurringVars φ)
    (hb : b ∈ occurringVars φ) :
    (occurringVars φ).idxOf a = (occurringVars φ).idxOf b ↔ a = b := by
  constructor
  · intro h
    have hx := List.getElem?_idxOf ha
    rw [h, List.getElem?_idxOf hb] at hx
    exact (Option.some.inj hx).symm
  · intro h
    rw [h]

/-- Counting the compact occurrences of a name is counting that raw word in the original table. -/
theorem compactNameCount_eq (φ : CNF) (a : ℕ) (ha : a ∈ occurringVars φ) :
    ((compactFormula φ).flatten.filter fun l => decide (l.1 = (occurringVars φ).idxOf a)).length =
      numWordMatches (encodeNat a) (occurrenceWords φ) := by
  rw [occurrenceWords_eq, numWordMatches_encodeNat, compactFormula_flatten,
    List.filter_map, List.filter_map, List.length_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro l hl
  have hn := compactName_eq_iff (mem_occurringVars_of_flatten hl) ha
  change decide ((occurringVars φ).idxOf l.1 = (occurringVars φ).idxOf a) = decide (l.1 = a)
  by_cases h : l.1 = a
  · simp [h]
  · have h' : (occurringVars φ).idxOf l.1 ≠ (occurringVars φ).idxOf a := fun eq => h (hn.mp eq)
    simp [h, h']

/-- Counting a selected variable before an ordinal is invariant under compact renaming. -/
theorem compactNamePrefixCount_eq (φ : CNF) (a : ℕ) (ha : a ∈ occurringVars φ) (j : ℕ) :
    (((compactFormula φ).flatten.take j).filter
      fun l => decide (l.1 = (occurringVars φ).idxOf a)).length =
      numWordMatches (encodeNat a) ((occurrenceWords φ).take j) := by
  rw [occurrenceWords_eq, ← List.map_take, numWordMatches_encodeNat, compactFormula_flatten,
    ← List.map_take, ← List.map_take, List.filter_map, List.filter_map, List.length_map,
    List.length_map]
  congr 1
  apply List.filter_congr
  intro l hl
  have hmem : l ∈ φ.flatten := (List.take_sublist j φ.flatten).subset hl
  have hn := compactName_eq_iff (mem_occurringVars_of_flatten hmem) ha
  change decide ((occurringVars φ).idxOf l.1 = (occurringVars φ).idxOf a) = decide (l.1 = a)
  by_cases h : l.1 = a
  · simp [h]
  · have h' : (occurringVars φ).idxOf l.1 ≠ (occurringVars φ).idxOf a := fun eq => h (hn.mp eq)
    simp [h, h']

/-- In the canonical graph, filter by the compact name to obtain the same count as the
bounded machine's word comparisons in the prepared occurrence table. -/
theorem prepareTriangles_count_eq (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3)
    (a : ℕ) (ha : a ∈ occurringVars (prepareFormula φ))
    (v : (prepareTriangles φ hw).UsedVariable)
    (hv : v.val.val = (occurringVars (prepareFormula φ)).idxOf a) :
    (prepareTriangles φ hw).occurrenceCount v =
      numWordMatches (encodeNat a) (occurrenceWords (prepareFormula φ)) := by
  let T := prepareTriangles φ hw
  let p (l : ℕ × Bool) := decide (l.1 = (occurringVars (prepareFormula φ)).idxOf a)
  have hn := compactNameCount_eq (prepareFormula φ) a ha
  rw [← prepareTriangles_cornerData φ hw] at hn
  change ((T.corners.map T.cornerData).filter p).length = _ at hn
  rw [List.filter_map, List.length_map] at hn
  change (T.corners.filter fun c => decide ((T.literalAt c).1 = v.val)).length = _
  have he : (fun c : T.Corner => decide ((T.literalAt c).1 = v.val)) = p ∘ T.cornerData := by
    funext c
    change decide ((T.literalAt c).1 = v.val) = decide ((T.literalAt c).1.val = _)
    rw [← hv]
    by_cases h : (T.literalAt c).1 = v.val
    · simp [h]
    · have h' : (T.literalAt c).1.val ≠ v.val.val := fun h' => h (Fin.ext h')
      simp [h, h']
  rwa [he]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
