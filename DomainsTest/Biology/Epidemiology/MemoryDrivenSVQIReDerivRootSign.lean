/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MemoryDrivenSVQIReDerivRootSign
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for the crossing direction of purely imaginary roots

Concrete checks of
`Domains.Biology.Epidemiology.MemoryDrivenSVQIReDerivRootSign.re_deriv_root_sign` at `w = 1`,
`L = π`, where `1 - e^(-i π) = 2`:

* `cPos` (all `A` zero, `B₀ = π / 2`): the nondegeneracy hypothesis holds, `K(1) = 0` and
  `K'(1) = 5`, so every differentiable root branch through `i` moves right; `i` is a root
  of `charFun cPos π (π / 2)`, so the `hζ₀` and pointwise root conditions at `T₀` are
  consistent.
* `cNeg` (all `A` zero, `B₀ = -3 π / 2`, `B₂ = -2 π`): the nondegeneracy hypothesis holds,
  `K(1) = 0` and `K'(1) = -3`, so every differentiable root branch through `i` moves left;
  `i` is a root of `charFun cNeg π (π / 2)`, so the `hζ₀` and pointwise root conditions at
  `T₀` are consistent.
* With all `B` zero the nondegeneracy hypothesis fails, so the theorem says nothing.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.MemoryDrivenSVQIReDerivRootSign

open Set Filter
open scoped Topology Real
open Domains.Biology.Epidemiology.MemoryDrivenSVQI
open Domains.Biology.Epidemiology.MemoryDrivenSVQIReDerivRootSign

/-- **Coefficients with positive crossing derivative.** All `A` zero, `B₀ = π / 2`,
`B₁ = B₂ = 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, (6) (the equation it
instantiates). -/
noncomputable def cPos : CharCoeffs where
  A₀ := 0
  A₁ := 0
  A₂ := 0
  A₃ := 0
  B₀ := π / 2
  B₁ := 0
  B₂ := 0

/-- **Coefficients with negative crossing derivative.** All `A` zero, `B₀ = -3 π / 2`,
`B₂ = -2 π`, `B₁ = 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, (6) (the equation it
instantiates). -/
noncomputable def cNeg : CharCoeffs where
  A₀ := 0
  A₁ := 0
  A₂ := 0
  A₃ := 0
  B₀ := -3 * π / 2
  B₁ := 0
  B₂ := -2 * π

private theorem hexp_neg_pi : Complex.exp (-((1 : ℝ) * Complex.I) * π) = -1 := by
  have harg : -((1 : ℝ) * Complex.I) * (π : ℂ) = (((-π : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
  simp

private theorem hQpos : cPos.B₂ * (((1 : ℝ)) * Complex.I) ^ 2 +
    cPos.B₁ * (((1 : ℝ)) * Complex.I) + cPos.B₀ = ((π / 2 : ℝ) : ℂ) := by
  simp [cPos]

private theorem hQne : ((π / 2 : ℝ) : ℂ) ≠ 0 := by
  have hpi2ne : (π : ℝ) / 2 ≠ 0 := div_ne_zero Real.pi_ne_zero two_ne_zero
  intro hcon
  exact hpi2ne (by simpa using congrArg Complex.re hcon)

private theorem hBpos : (cPos.B₂ * ((1 : ℝ) * Complex.I) ^ 2 +
    cPos.B₁ * ((1 : ℝ) * Complex.I) + cPos.B₀) *
    (1 - Complex.exp (-((1 : ℝ) * Complex.I) * π)) ≠ 0 := by
  rw [hQpos, hexp_neg_pi]
  simp only [sub_neg_eq_add, one_add_one_eq_two]
  exact mul_ne_zero hQne two_ne_zero

private theorem hQIneg : (cNeg.B₂ : ℂ) * Complex.I ^ 2 + (cNeg.B₁ : ℂ) * Complex.I +
    (cNeg.B₀ : ℂ) = ((π / 2 : ℝ) : ℂ) := by
  have hI2 : Complex.I ^ 2 = (-1 : ℂ) := by rw [pow_two, Complex.I_mul_I]
  rw [hI2]
  simp only [cNeg]
  rw [Complex.ofReal_zero, zero_mul, add_zero]
  have e1 : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by simp
  rw [e1, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply Complex.ofReal_inj.mpr
  ring

private theorem hQneg : cNeg.B₂ * (((1 : ℝ)) * Complex.I) ^ 2 +
    cNeg.B₁ * (((1 : ℝ)) * Complex.I) + cNeg.B₀ = ((π / 2 : ℝ) : ℂ) := by
  have hi1 : (((1 : ℝ)) : ℂ) * Complex.I = Complex.I := by norm_num
  rw [hi1]
  exact hQIneg

private theorem hBneg : (cNeg.B₂ * ((1 : ℝ) * Complex.I) ^ 2 +
    cNeg.B₁ * ((1 : ℝ) * Complex.I) + cNeg.B₀) *
    (1 - Complex.exp (-((1 : ℝ) * Complex.I) * π)) ≠ 0 := by
  rw [hQneg, hexp_neg_pi]
  simp only [sub_neg_eq_add, one_add_one_eq_two]
  exact mul_ne_zero hQne two_ne_zero

private theorem hfunPos : crossingFun cPos π =
    fun x : ℝ => x ^ 5 + (-1 / 2) * (1 - Real.cos (√x * π)) := by
  ext x
  simp only [crossingFun, cPos]
  have hpi2 : (π : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp
  ring

private theorem hpow5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * (1 : ℝ) ^ 4) 1 := by
  have h := (hasDerivAt_id (1 : ℝ)).pow 5
  have hval : (5 : ℝ) * 1 ^ 4 = ↑5 * id (1 : ℝ) ^ (5 - 1) * 1 := by simp
  rw [hval]
  exact h

private theorem hcos1 : HasDerivAt (fun x : ℝ => Real.cos (√x * π))
    (-Real.sin (√1 * π) * ((1 / (2 * √1)) * π)) 1 := by
  have hsqrt := Real.hasDerivAt_sqrt (show (1 : ℝ) ≠ 0 by norm_num)
  have harg : HasDerivAt (fun x : ℝ => √x * π) ((1 / (2 * √1)) * π) 1 :=
    hsqrt.mul_const π
  exact (Real.hasDerivAt_cos _).comp 1 harg

private theorem hderivPos : deriv (crossingFun cPos π) ((1 : ℝ) ^ 2) = 5 := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - Real.cos (√x * π))
      (-(-Real.sin (√1 * π) * ((1 / (2 * √1)) * π))) 1 := hcos1.const_sub 1
  have hR : HasDerivAt (fun x : ℝ => (-1 / 2) * (1 - Real.cos (√x * π)))
      ((-1 / 2) * (-(-Real.sin (√1 * π) * ((1 / (2 * √1)) * π)))) 1 :=
    HasDerivAt.const_mul _ h1
  have hsum := hpow5.add hR
  have h1sq : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h2 : deriv (fun x : ℝ => x ^ 5 + (-1 / 2) * (1 - Real.cos (√x * π))) 1 =
      5 * 1 ^ 4 + (-1 / 2) * (-(-Real.sin (√1 * π) * ((1 / (2 * √1)) * π))) :=
    hsum.deriv
  rw [h1sq, hfunPos, h2]
  norm_num [Real.sqrt_one, Real.sin_pi]

private theorem hKpos : 0 < deriv (crossingFun cPos π) ((1 : ℝ) ^ 2) := by
  rw [hderivPos]
  norm_num

private theorem hK1pos : crossingFun cPos π 1 = 0 := by
  rw [hfunPos]
  norm_num [Real.sqrt_one, Real.cos_pi]

private theorem hpow2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (1 : ℝ)) 1 := by
  have h := (hasDerivAt_id (1 : ℝ)).pow 2
  have hval : (2 : ℝ) * 1 = ↑2 * id (1 : ℝ) ^ (2 - 1) * 1 := by simp
  rw [hval]
  exact h

private theorem hfunNeg : crossingFun cNeg π =
    fun x : ℝ => x ^ 5 + (-8 * x ^ 2 + 12 * x - 9 / 2) * (1 - Real.cos (√x * π)) := by
  ext x
  simp only [crossingFun, cNeg]
  have hpi2 : (π : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp
  ring

private theorem hquad : HasDerivAt (fun x : ℝ => -8 * x ^ 2 + 12 * x - 9 / 2) (-4 : ℝ) 1 := by
  have h8 : HasDerivAt (fun x : ℝ => -8 * x ^ 2) (-8 * (2 * (1 : ℝ))) 1 :=
    HasDerivAt.const_mul _ hpow2
  have h12 : HasDerivAt (fun x : ℝ => 12 * x) (12 * (1 : ℝ)) 1 :=
    HasDerivAt.const_mul _ (hasDerivAt_id (1 : ℝ))
  have hc : HasDerivAt (fun _ : ℝ => (9 : ℝ) / 2) 0 1 := hasDerivAt_const 1 _
  have h := (h8.add h12).sub hc
  have hval : (-4 : ℝ) = -8 * (2 * (1 : ℝ)) + 12 * (1 : ℝ) - 0 := by norm_num
  rw [hval]
  exact h

private theorem hderivNeg : deriv (crossingFun cNeg π) ((1 : ℝ) ^ 2) = -3 := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - Real.cos (√x * π))
      (-(-Real.sin (√1 * π) * ((1 / (2 * √1)) * π))) 1 := hcos1.const_sub 1
  have hprod := hquad.mul h1
  have hsum := hpow5.add hprod
  have h1sq : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h2 : deriv (fun x : ℝ => x ^ 5 + (-8 * x ^ 2 + 12 * x - 9 / 2) * (1 - Real.cos (√x * π))) 1 =
      5 * 1 ^ 4 + ((-4) * (1 - Real.cos (√1 * π)) +
        (-8 * 1 ^ 2 + 12 * 1 - 9 / 2) * (-(-Real.sin (√1 * π) * ((1 / (2 * √1)) * π)))) :=
    hsum.deriv
  rw [h1sq, hfunNeg, h2]
  norm_num [Real.sqrt_one, Real.sin_pi, Real.cos_pi]

private theorem hKneg : deriv (crossingFun cNeg π) ((1 : ℝ) ^ 2) < 0 := by
  rw [hderivNeg]
  norm_num

private theorem hK1neg : crossingFun cNeg π 1 = 0 := by
  rw [hfunNeg]
  norm_num [Real.sqrt_one, Real.cos_pi]

private theorem hexp_neg_I_pi : Complex.exp (-Complex.I * (π : ℂ)) = -1 := by
  have harg : -Complex.I * (π : ℂ) = (((-π : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
  simp

private theorem hexp_neg_I_half_pi :
    Complex.exp (-Complex.I * ((π / 2 : ℝ) : ℂ)) = -Complex.I := by
  have harg : -Complex.I * ((π / 2 : ℝ) : ℂ) = (((-(π / 2) : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]

private theorem hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
  have hI2 : Complex.I ^ 2 = (-1 : ℂ) := by rw [pow_two, Complex.I_mul_I]
  calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
  _ = (-1 : ℂ) ^ 2 := by rw [hI2]
  _ = 1 := by norm_num

private theorem hCpi_ne : ((π : ℝ) : ℂ) ≠ 0 := by
  intro hcon
  exact Real.pi_ne_zero (by simpa using congrArg Complex.re hcon)

private theorem hIpi : Complex.I * ((π : ℝ) : ℂ) ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero hCpi_ne

private theorem hQposI : (cPos.B₂ : ℂ) * Complex.I ^ 2 + (cPos.B₁ : ℂ) * Complex.I +
    (cPos.B₀ : ℂ) = ((π / 2 : ℝ) : ℂ) := by
  simp [cPos]

/-- **A root at `i` for `cPos`.** With `L = π` and `T₀ = π / 2`, `i` is a root of
`charFun cPos π (π / 2)`, so the `hζ₀` and pointwise root conditions at `T₀` are
consistent. -/
theorem root_at_I_pos : charFun cPos π (π / 2) Complex.I = 0 := by
  have hne := hIpi
  simp only [charFun]
  rw [hI4, hQposI, hexp_neg_I_pi, hexp_neg_I_half_pi]
  simp only [cPos, Complex.ofReal_zero, zero_mul, add_zero, sub_neg_eq_add,
    one_add_one_eq_two]
  field_simp
  push_cast
  ring

/-- **A root at `i` for `cNeg`.** With `L = π` and `T₀ = π / 2`, `i` is a root of
`charFun cNeg π (π / 2)`, so the `hζ₀` and pointwise root conditions at `T₀` are
consistent. -/
theorem root_at_I_neg : charFun cNeg π (π / 2) Complex.I = 0 := by
  have hne := hIpi
  simp only [charFun]
  rw [hI4, hQIneg, hexp_neg_I_pi, hexp_neg_I_half_pi]
  simp only [cNeg, Complex.ofReal_zero, zero_mul, add_zero, sub_neg_eq_add,
    one_add_one_eq_two]
  field_simp
  push_cast
  ring

/-- **Rightward crossing for `cPos`.** With `L = π` and `w = 1`, `K'(1) = 5 > 0`, so every
differentiable root branch through `i` moves right.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, Proposition 8. -/
theorem crossing_right_of_branch {ζ : ℝ → ℂ} {ζ' : ℂ} {T₀ : ℝ} (hζ : HasDerivAt ζ ζ' T₀)
    (hroot : ∀ᶠ T in 𝓝 T₀, charFun cPos π T (ζ T) = 0) (hζ₀ : ζ T₀ = (1 : ℝ) * Complex.I) :
    0 < ζ'.re :=
  (re_deriv_root_sign cPos Real.pi_pos (by norm_num) hBpos hζ hroot hζ₀).1 hKpos

/-- **Leftward crossing for `cNeg`.** With `L = π` and `w = 1`, `K'(1) < 0`, so every
differentiable root branch through `i` moves left.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, Proposition 8. -/
theorem crossing_left_of_branch {ζ : ℝ → ℂ} {ζ' : ℂ} {T₀ : ℝ} (hζ : HasDerivAt ζ ζ' T₀)
    (hroot : ∀ᶠ T in 𝓝 T₀, charFun cNeg π T (ζ T) = 0) (hζ₀ : ζ T₀ = (1 : ℝ) * Complex.I) :
    ζ'.re < 0 :=
  (re_deriv_root_sign cNeg Real.pi_pos (by norm_num) hBneg hζ hroot hζ₀).2 hKneg

/-- **The nondegeneracy hypothesis can fail.** With all `B` zero, the delayed factor vanishes.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, Proposition 8. -/
example : ¬ (({ cPos with B₀ := 0 } : CharCoeffs).B₂ * ((1 : ℝ) * Complex.I) ^ 2 +
    ({ cPos with B₀ := 0 } : CharCoeffs).B₁ * ((1 : ℝ) * Complex.I) +
    ({ cPos with B₀ := 0 } : CharCoeffs).B₀) *
    (1 - Complex.exp (-((1 : ℝ) * Complex.I) * π)) ≠ 0 := by
  simp [cPos]

end DomainsTest.Biology.Epidemiology.MemoryDrivenSVQIReDerivRootSign
