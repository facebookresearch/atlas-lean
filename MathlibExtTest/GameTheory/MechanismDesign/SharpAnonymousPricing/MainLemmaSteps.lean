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
`leftCDF = 2/3`), `isRegular_equalRevenueLaw`, a strict singleton comparison via
`strictMonoOn_apRevenueAt_lemma2` and `SingleItemPricing.strictMonoOn_mul_one_sub_prod_div`, and
standard axioms on the main instance-level chop, merge, high-price limit, and linear-tail cutoff
monotonicity theorems.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.MainLemmaSteps

open MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

private theorem leftCDF_er1_two : leftCDF (equalRevenueLaw 1) 2 = 2 / 3 := by
  rw [leftCDF_equalRevenueLaw (by norm_num) (by norm_num)]
  norm_num

private theorem isRegular_er1 : IsRegular (equalRevenueLaw 1) :=
  isRegular_equalRevenueLaw (by norm_num)

private theorem apRevenueAt_er1_strict :
    apRevenueAt (Fin.cons (equalRevenueLaw 1) Fin.elim0 : Fin 1 → MeasureTheory.Measure ℝ) 1 <
      apRevenueAt (Fin.cons (equalRevenueLaw 1) Fin.elim0 : Fin 1 → MeasureTheory.Measure ℝ) 2 :=
  strictMonoOn_apRevenueAt_lemma2 (n := 0) (r := Fin.elim0) (a := Fin.elim0) (r₀ := 1)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (by norm_num) (Or.inl (by norm_num))
    ⟨by norm_num, fun i => i.elim0⟩ ⟨by norm_num, fun i => i.elim0⟩ (by norm_num)

#print axioms chop_apRevenueAt_le
#print axioms merge_apRevenueAt_le
#print axioms tendsto_apRevenueAt_atTop
#print axioms strictMonoOn_apRevenueAt_lemma2

end MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.MainLemmaSteps
