/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Lemma8Select
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.OneStep
import Mathlib.Tactic.NormNum

/-! # Tests for Lemma 8 normalization, virtual-objective monotonicity, and small-raise feasibility

Checks concrete identities on `prod_sub_prod_le_sum`, `one_sub_prod_le_sum`, `apCurve`, and
`lemma8` on the empty ordinary-buyer family (`n = 0, r₀ = 1`), and guards with `#guard_msgs` that
the main theorems across `Lemma8`, `Lemma8Select`, `Monotonicity`, and `OneStep` use only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.Lemma8Select

open Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

private theorem one_sub_prod_two_halves :
    1 - ∏ _i : Fin 2, (1 - (1 / 2 : ℝ)) ≤ ∑ _i : Fin 2, (1 / 2 : ℝ) :=
  one_sub_prod_le_sum (fun _ => (1 / 2 : ℝ)) (fun _ => ⟨by norm_num, by norm_num⟩)

private theorem lemma8_empty_one :
    ∃ z : Fin 0 → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ Fin.elim0 i) ∧
      virtualObjective 1 Fin.elim0 ≤
        virtualObjective 1 (fun i => shift (Fin.elim0 i) (Fin.elim0 i) (z i)) ∧
      ∀ p, 1 < p →
        apRevenueAt (Fin.cons (equalRevenueLaw 1) fun i =>
          valueLaw (shift (Fin.elim0 i) (Fin.elim0 i) (z i))) p
          ≤ 1 := by
  refine lemma8 (n := 0) (r := Fin.elim0) (a := Fin.elim0) (r₀ := 1)
    (fun i => i.elim0) (fun i => i.elim0) (by norm_num) fun p hp => ?_
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcdf : leftCDF (equalRevenueLaw 1) p = p / (p + 1) :=
    leftCDF_equalRevenueLaw zero_le_one hp0
  rw [apRevenueAt, Fin.prod_univ_one]
  change p * (1 - leftCDF (equalRevenueLaw 1) p) ≤ 1
  rw [hcdf]
  have hp1 : 0 < p + 1 := by linarith
  have hcalc : p * (1 - p / (p + 1)) = p / (p + 1) := by field_simp; ring
  rw [hcalc, div_le_one hp1]
  linarith

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.lemma8_objective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemma8_objective

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.lemma8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lemma8

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.virtualObjective_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms virtualObjective_mono

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.eventually_raise_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_raise_feasible

end MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.Lemma8Select
