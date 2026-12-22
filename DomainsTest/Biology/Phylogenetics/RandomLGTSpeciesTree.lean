/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.RandomLGTSpeciesTree
import Mathlib.Tactic.NormNum

open Finset Domains.Biology.Phylogenetics.RandomLGT
open scoped NNReal

-- The balanced four-leaf species hierarchy is an actual instance of the timed model.
private def fourNodes : Finset (Finset ℕ) :=
  {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, range 4}

private theorem fourBinary :
    MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.IsBinaryHierarchy (range 4) fourNodes := by
  unfold MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.IsBinaryHierarchy
  decide

private noncomputable def four : SpeciesTree 4 0 where
  nodes := fourNodes
  binary := fourBinary
  bifurcating := by decide
  extant_pos := by decide
  time C := (4 - C.card : ℕ)
  root_time := by simp
  increasing := by
    intro A _ B hb hlt
    have h1 := card_lt_card hlt
    have h2 := card_le_card (fourBinary.2.1 B hb).2
    rw [Finset.card_range] at h2
    exact_mod_cast (show 4 - B.card < 4 - A.card by omega)
  contemporaneous := by simp
  rate _ := 1
  rate_pos := by simp

example : displays four.extantTopology (range 4) {{0, 1}, {2, 3}} = true ∧
    displays four.extantTopology (range 4) {{0, 2}, {1, 3}} = false := by decide

-- An unrestricted observation can contain competing two-versus-two traces: split presence
-- alone is not uniqueness. This does not claim that such an observation is generated.
example : let G : Observation := (range 4, {{0, 1}, {2, 3}, {0, 2}, {1, 3}})
          displays G (range 4) {{0, 1}, {2, 3}} = true ∧
            displays G (range 4) {{0, 2}, {1, 3}} = true := by decide

-- No quartet exists on one taxon. Every choice returns the label itself with no edge splits.
example (pick : Finset (Fin 1) → Finset (Finset (Fin 1))) :
    compatibleOutputs pick = {(range 1, ∅)} := by simp [compatibleOutputs]

-- With no genes the constant correct and incorrect estimators have inner errors zero and one.
example (p : unitInterval) : four.estimationError (N := 0) p (fun _ => four.extantTopology) = 0 ∧
    four.estimationError (N := 0) p (fun _ => (∅, ∅)) = 1 := by
  let : MeasureTheory.IsProbabilityMeasure four.seedLaw := by
    unfold SpeciesTree.seedLaw
    infer_instance
  have different : (∅, ∅) ≠ four.extantTopology := by decide
  simp [SpeciesTree.estimationError, different]

-- No observed genes: the frequency is zero, not a uniform allocation to all resolutions.
example (g : Fin 0 → Observation) (X : Finset ℕ) (ρ : Finset (Finset ℕ)) :
    quartetFrequency g X ρ = 0 := by simp [quartetFrequency]

-- Following the younger recipient jump first moves taxon 0 onto lineage 1;
-- it then follows the older jump onto lineage 2. A cut between the jumps sees only the first.
example (a b t : ℝ≥0) (ha : 0 < a) (hb : 0 < b) (ht : b < t) (hta : t < a) :
    ancestor 0 0 [(a, {0}, {1}), (b, {1}, {2})] = 2 ∧
      ancestor t 0 [(a, {0}, {1}), (b, {1}, {2})] = 1 := by
  simp [ancestor, ha, hb, hta, not_lt_of_ge ht.le]

-- The third gene omits taxon 3 and does not enter the denominator. One of the
-- remaining two votes for 01|23 and the other for 02|13.
private def observations : Fin 3 → Observation :=
  ![(range 4, {{0, 1}, {2, 3}}), (range 4, {{0, 2}, {1, 3}}), (range 3, {{0, 1}, {2}})]

example : quartetFrequency observations (range 4) {{0, 1}, {2, 3}} = 1 / 2 := by
  let X := range 4
  let ρ : Finset (Finset ℕ) := {{0, 1}, {2, 3}}
  let C := univ.filter fun i : Fin 3 => X ⊆ (observations i).1
  have hC : C.card = 2 := by decide
  have hW : (C.filter fun i => displays (observations i) X ρ).card = 1 := by decide
  change (((C.filter fun i => displays (observations i) X ρ).card : ℕ) : ℝ) / C.card = _
  rw [hC, hW]
  norm_num
