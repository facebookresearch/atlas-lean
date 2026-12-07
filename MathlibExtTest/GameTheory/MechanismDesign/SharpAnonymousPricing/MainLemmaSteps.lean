/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.APShape
import Mathlib.Tactic.NormNum

/-! # Tests for `MainLemmaSteps` and `APShape`

Verifies concrete evaluations of `leftCDF_equalRevenueLaw` (`equalRevenueLaw 1` at price `2` has
`leftCDF = 2/3`), `isRegular_equalRevenueLaw`, `equalRevenueAP`, and standard axioms on the main
instance-level Lemma 6, Step I, Lemma 9 and Lemma 10 theorems.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.MainLemmaSteps

open MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

private theorem leftCDF_er1_two : leftCDF (equalRevenueLaw 1) 2 = 2 / 3 := by
  rw [leftCDF_equalRevenueLaw (by norm_num) (by norm_num)]
  norm_num

private theorem isRegular_er1 : IsRegular (equalRevenueLaw 1) :=
  isRegular_equalRevenueLaw (by norm_num)

private theorem equalRevenueAP_one_strict :
    equalRevenueAP (fun _ : Fin 1 => (1 : ℝ)) 1 <
      equalRevenueAP (fun _ : Fin 1 => (1 : ℝ)) 2 :=
  strictMonoOn_equalRevenueAP (fun _ => by norm_num) ⟨0, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num)

#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.chop_apRevenueAt_le
#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.merge_apRevenueAt_le
#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.tendsto_apRevenueAt_atTop
#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.strictMonoOn_apRevenueAt_lemma2

end MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.MainLemmaSteps
