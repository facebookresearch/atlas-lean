/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep

/-! Tests for `MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep`. -/

set_option autoImplicit false

namespace MathlibExtTest.RieszThorinStep

open MeasureTheory MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep

/-- The deformation is the identity at `λ = 1`. -/
example (N : ℝ) : phase 1 N (2 + Complex.I) = 2 + Complex.I := phase_one N _

/-- The deformation kills `0`. -/
example (lam : ℂ) (N : ℝ) : phase lam N 0 = 0 := phase_zero lam N

/-- The empty step function is `0`. -/
example (x : ℂ) : stepFun (∅ : Finset ℕ) (fun _ => (1 : ℂ)) (fun _ => (Set.univ : Set ℂ)) x = 0 := by
  simp [stepFun]

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.stepFun_eq_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.stepFun_eq_of_mem

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.enorm_stepFun_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.enorm_stepFun_rpow

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.lintegral_enorm_stepFun_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.lintegral_enorm_stepFun_rpow

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.eLpNorm_stepFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.eLpNorm_stepFun

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.enorm_integral_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.enorm_integral_mul_le

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.phase_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.phase_one

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.norm_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.norm_phase

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.norm_phase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.norm_phase_le

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.norm_phase_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.norm_phase_rpow

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.eLpNorm_stepFun_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.eLpNorm_stepFun_phase

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.integral_stepFun_mul_stepFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.integral_stepFun_mul_stepFun

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.norm_integral_mul_le_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep.norm_integral_mul_le_interp

end MathlibExtTest.RieszThorinStep
