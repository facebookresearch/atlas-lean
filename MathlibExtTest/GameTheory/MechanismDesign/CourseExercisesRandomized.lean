/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesSemantics
meta import MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesSemantics

/-!
# Course exercise 2.4: one table, two randomizations

The table `L ↦ (x = 1/2, t = 1/2)`, `H ↦ (x = 1, t = 2)` is DSIC. It is the even mixture of two
deterministic mechanisms in two ways: (A) "L buys at 1, H buys at 2" with "L gets nothing, H
buys at 2", where the first component is not DSIC; (B) posted prices `1` and `3` (an indifferent
buyer buys), where both components are DSIC. Universal truthfulness (Nisan 2007, Definition
9.38) asks every component to be DSIC, so (B) is universally truthful and (A) is not.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesRandomized

open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
open MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesSemantics

def tableQ (r : Profile T1) (o : Fin 2) : ℚ :=
  if r 0 = 0 then 1 / 2 else (if o = 1 then 1 else 0)
def tableT (r : Profile T1) (_ : Fin 1) : ℚ := if r 0 = 0 then 1 / 2 else 2

/-- (A), first component: `L` buys at `1`, `H` buys at `2`. -/
def a1Q (_ : Profile T1) (o : Fin 2) : ℚ := if o = 1 then 1 else 0
def a1T (r : Profile T1) (_ : Fin 1) : ℚ := if r 0 = 0 then 1 else 2
/-- (A), second component: `L` gets nothing, `H` buys at `2`. -/
def a2Q (r : Profile T1) (o : Fin 2) : ℚ :=
  if r 0 = 0 then (if o = 0 then 1 else 0) else (if o = 1 then 1 else 0)
def a2T (r : Profile T1) (_ : Fin 1) : ℚ := if r 0 = 0 then 0 else 2

/-- **Exercise 2.4.** The table is DSIC; both decompositions average to it; in (A) the first
component is not DSIC (`H` gains by reporting `L`) and the second is; in (B) both posted prices
are DSIC. -/
theorem ex2_4 :
    IsDSIC revenueI tableQ tableT ∧
      (∀ r o, tableQ r o = 1 / 2 * a1Q r o + 1 / 2 * a2Q r o) ∧
      (∀ r i, tableT r i = 1 / 2 * a1T r i + 1 / 2 * a2T r i) ∧
      ¬ IsDSIC revenueI a1Q a1T ∧ IsDSIC revenueI a2Q a2T ∧
      (∀ r o, tableQ r o = 1 / 2 * postedQ 1 r o + 1 / 2 * postedQ 3 r o) ∧
      (∀ r i, tableT r i = 1 / 2 * postedT 1 r i + 1 / 2 * postedT 3 r i) ∧
      IsDSIC revenueI (postedQ 1) (postedT 1) ∧ IsDSIC revenueI (postedQ 3) (postedT 3) := by
  unfold IsDSIC
  decide +kernel

end MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesRandomized
