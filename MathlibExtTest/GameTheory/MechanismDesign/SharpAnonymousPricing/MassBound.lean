/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.NormalizationSup
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.MassBound
import Mathlib.Tactic.NormNum

/-! # Tests for family assembly, near-tight normalization, and high-price mass bound

Checks `one_sub_prod_ge` on two values `1 / 4` and `equalRevenue_sup_not_attained`, and guards
with `#guard_msgs` that the main theorems across `Assembly`, `Normalization`, `NormalizationSup`,
and `MassBound` depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.MassBound

open Set
open MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

private theorem bonferroni_two_quarters :
    (∑ _i : Fin 2, (1 / 4 : ℝ)) - (∑ _i : Fin 2, (1 / 4 : ℝ)) ^ 2 ≤
      1 - ∏ _i : Fin 2, (1 - (1 / 4 : ℝ)) :=
  one_sub_prod_ge (fun _ => (1 / 4 : ℝ)) (fun _ => ⟨by norm_num, by norm_num⟩)

private theorem eq_rev_not_attained :
    ¬ ∃ p₀ > 0, 1 ≤ apCurve (Fin.cons (fun q : ℝ => 1 * (1 - q)) (fun i : Fin 0 => i.elim0) :
      Fin 1 → ℝ → ℝ) p₀ :=
  equalRevenue_sup_not_attained

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.maximizer_seller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maximizer_seller

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.not_obligationBeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_obligationBeta

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.exists_unsaturated_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_unsaturated_sup

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.tendsto_apCurve_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_apCurve_atTop

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.maximizer_mass_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maximizer_mass_le_one

end MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.MassBound
