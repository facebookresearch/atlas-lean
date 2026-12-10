/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderZigzag

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderZigzag`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderZigzag

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Martingale.BurkholderBellman
open MathlibExt.Probability.Martingale.BurkholderZigzag
open MathlibExt.Analysis.BeurlingAhlfors (pstar)

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- The zigzag property holds for every `p > 1`, as stated in `BurkholderBellman`. -/
example {p : ℝ} (hp : 1 < p) : BurkholderZigzag p := burkholderZigzag hp

/-- A concrete instance at an exponent other than `2`, with a step crossing both axes. -/
example : burkholderU 3 (1 + -3) (2 + (-1 / 2) * -3) ≤
    burkholderU 3 1 2 + burkholderD 3 1 2 (-1 / 2) * -3 :=
  burkholderZigzag (by norm_num) 1 2 (-1 / 2) (-3) (by norm_num [abs_of_neg])

/-- The sharp bound now needs only the majorization property. -/
example [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 < p) (hM : BurkholderMajorizes p)
    {f g ε : ℕ → Ω → ℝ} (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    ∫ ω, |g N ω| ^ p ∂μ ≤ (pstar p - 1) ^ p * ∫ ω, |f N ω| ^ p ∂μ :=
  integral_rpow_le_burkholder_of_majorizes hp hM hT hf hfp N

/-- The kink of `u_p` at the `y`-axis is concave: `∂ₐG ≤ 0`. -/
example : quadGa 3 0 1 ≤ 0 := quadGa_nonpos (by norm_num) le_rfl zero_le_one

/-- The two structural constants used for concavity. -/
example {p : ℝ} (hp : 1 < p) : p - 1 ≤ burkholderβ p ∧ 1 ≤ (p - 1) * burkholderβ p :=
  ⟨sub_one_le_burkholderβ p, one_le_mul_burkholderβ hp⟩

#print axioms sub_one_le_burkholderβ
#print axioms one_le_mul_burkholderβ
#print axioms burkholderD_eq
#print axioms quadGa_nonpos
#print axioms quadGb_zero_nonpos
#print axioms quad_second_nonpos
#print axioms quadG_tangent
#print axioms SegOK.trans
#print axioms coord_fwd
#print axioms coord_bwd
#print axioms segOK_of_noCross
#print axioms segOK_of_noCrossX
#print axioms segOK
#print axioms burkholderD_neg
#print axioms burkholderZigzag
#print axioms integral_rpow_le_burkholder_of_majorizes

end MathlibExtTest.BurkholderZigzag
