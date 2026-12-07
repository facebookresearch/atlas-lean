/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.DiminishLink
import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.DilatedSegment
import Mathlib.Tactic.NormNum

/-! # Tests for the single-buyer DIMINISH step, Lemma 21 lower bound, and Lemma 20 (E1) link

Checks concrete properties of `capCurve` and `dilateCurve_eq_capCurve` on `r(q) = q` with
scaling `c = 2`, cap `u = 1`, and cutoff `a = 1/2`, together with standard-axiom verification on
the headline theorems across `PreprocessChord`, `DilatedSegment`, `DiminishBuyer`, `StepInterface`,
`StepE1`, `Lemma21Lower`, and `DiminishLink`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.DiminishLink

open Set
open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

private theorem capCurve_id_half :
    capCurve (fun q : ℝ => q) 2 1 (1 / 2) = 1 / 4 := by
  unfold capCurve
  norm_num

private theorem dilateCurve_id_eq_capCurve :
    dilateCurve (fun q : ℝ => q) 2 1 (1 / 2) (1 / 4) = capCurve (fun q : ℝ => q) 2 1 (1 / 4) :=
  dilateCurve_eq_capCurve (by norm_num) (concaveOn_id (convex_Icc 0 1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.concaveOn_capCurve
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.dilateCurve_eq_capCurve
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.oddsData_diminish
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.sellQuantile_diminishCurve
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.hlink_diminishCurve
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.lemma20_E1_step_lower

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.DiminishLink
