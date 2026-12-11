/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SequenceComparisonShared

/-!
# Tests of the shared model for comparing two random letter sequences

The fields of `IIDLetters` at the first letters of both sequences: the first letter of each
sequence is measurable, and the first letter of the second sequence has the law of the first
letter of the first.
-/

namespace DomainsTest.Biology.ComputationalBiology.SequenceComparisonShared

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.ComputationalBiology.SequenceComparisonShared

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {P : Measure Ω} {Z : ℕ ⊕ ℕ → Ω → α}

example (h : IIDLetters P Z) : Measurable (Z (Sum.inl 1)) :=
  h.measurable (Sum.inl 0)

example (h : IIDLetters P Z) : Measurable (Z (Sum.inr 1)) :=
  h.measurable (Sum.inr 0)

example (h : IIDLetters P Z) : P.map (Z (Sum.inr 1)) = P.map (Z (Sum.inl 1)) :=
  (h.identDistrib (Sum.inr 0)).map_eq

example (h : IIDLetters P Z) :
    iIndepFun (fun a => Z (Sum.map Nat.succ Nat.succ a)) P :=
  h.indep

/- `IIDLetters` is satisfiable: under the Dirac measure on the one-point space `Unit`, the two
letter sequences that are constantly `()` are measurable, independent and identically
distributed. -/
example : IIDLetters (Measure.dirac ()) (fun (_ : ℕ ⊕ ℕ) (_ : Unit) => ()) where
  measurable _ := measurable_const
  indep := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    simp only [Measure.dirac_apply, Set.indicator_apply, Set.mem_iInter, Set.mem_preimage,
      Pi.one_apply, Finset.prod_boole]
  identDistrib _ := IdentDistrib.refl aemeasurable_const

end DomainsTest.Biology.ComputationalBiology.SequenceComparisonShared
