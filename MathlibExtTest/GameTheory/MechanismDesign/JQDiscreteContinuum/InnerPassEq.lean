/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.InnerPassEq
import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma30
import Mathlib.Tactic.NormNum

/-! # Tests for multi-buyer selection, inner-pass preservation, and Lemma 30

Verifies `le_potRight`, `le_potLeft`, `potLeft_le`, `virtualCDF_mem`, `diminishTopCurve_eq`,
and standard axioms on the main inner-pass and Lemma 30 theorems.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.InnerPassEq

open Set
open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

private theorem potLeft_const (c x : ℝ) : potLeft (fun _ : ℝ => c) x = c :=
  le_antisymm (potLeft_le antitone_const (by linarith : x - 1 < x))
    (le_potLeft antitone_const x)

private theorem virtualCDF_zero_curve_mem (x : ℝ) :
    virtualCDF (fun _ : ℝ => (0 : ℝ)) x ∈ Icc (0 : ℝ) 1 :=
  virtualCDF_mem (concaveOn_const 0 (convex_Icc 0 1)) x

#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.le_potRight
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.rightQuantile_le
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.diminishTopCurve_eq
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.virtualCDF_mem

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.InnerPassEq
