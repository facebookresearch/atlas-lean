/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.Combinatorics.BarkerSequence.Statement
import OpenConjectures.Combinatorics.ErdosProblem1167.Results.Counterexamples
import OpenConjectures.Combinatorics.IncreasingTripleSequences.Statement
import OpenConjectures.Geometry.AtiyahSutcliffeLinearIndependence.Statement
import OpenConjectures.GroupTheory.AndrewsCurtis.Statement
import OpenConjectures.NumberTheory.ErdosProblem1192.Results.RepresentationChecks
import OpenConjectures.NumberTheory.ErdosProblem338.Statement
import OpenConjectures.NumberTheory.ErdosProblem450.Helper.Definitions
import OpenConjectures.NumberTheory.GoormaghtighConjecture.Statement
import OpenConjectures.NumberTheory.OeisA1146.Results.DivisibilityFact
import OpenConjectures.NumberTheory.OeisA159829.Results.Counterexample

/-! Client checks for the additional attributed statements, helpers, and results. -/

open OpenConjectures.Combinatorics OpenConjectures.Geometry
open OpenConjectures.GroupTheory OpenConjectures.NumberTheory

#check (BarkerSequence.conjecture : Prop)
#check (IncreasingTripleSequences.maximalLengthLeStrong 3 : Prop)
#check (AtiyahSutcliffeLinearIndependence.conjecture : Prop)
#check (AndrewsCurtis.conjecture : Prop)
#check (ErdosProblem338.conjecture : Prop)
#check (GoormaghtighConjecture.conjecture : Prop)
#check ErdosProblem1167.without_side_conditions_is_false

example : BarkerSequence.aperiodicAutocorrelation [] 0 = 0 := rfl
example : BarkerSequence.aperiodicAutocorrelation [1, 1, 1, -1] 1 = 1 := by decide
example : IncreasingTripleSequences.ltTwo (fun _ => (0 : ℕ)) (fun _ => 1) := by
  unfold IncreasingTripleSequences.ltTwo
  decide
example : ¬ IncreasingTripleSequences.ltTwo (fun _ => (1 : ℕ)) (fun _ => 1) := by
  unfold IncreasingTripleSequences.ltTwo
  decide
example : GoormaghtighConjecture.repunit 2 5 = 31 := by decide
example : GoormaghtighConjecture.HasTwoNontrivialRepunitRepresentations 31 := by
  refine ⟨2, 5, 5, 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
example : ErdosProblem450.HasMediumDivisor 2 3 := ⟨3, by decide, by decide, by decide⟩
example (A : Set ℕ) : ErdosProblem1192.f_r A 0 0 = 1 :=
  ErdosProblem1192.f_r_zero_zero A
example : OeisA1146.divisibility_fact := OeisA1146.divisibility_fact_true
example : ¬ OeisA159829.conjecture1 := OeisA159829.not_conjecture1

#check_failure (show BarkerSequence.conjecture from BarkerSequence.conjecture)
#check_failure (show AndrewsCurtis.conjecture from AndrewsCurtis.conjecture)
