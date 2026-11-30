/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Linearisation of the generalized Allee model

Model 1 of Bastian et al. is the generalized Allee model for the number `x ≥ 0` of cancer cells,

  `x' = -ν ^ 2 * r * x * (1 - (x / A) ^ (1 / ν)) * (1 - (x / K) ^ (1 / ν))`,

with a fixed extinction threshold `A` (the immune response) below the carrying capacity `K`.
Its linearisation rates are the derivatives of the right-hand side at `A` and at `K`:
`ν * r * (1 - (A / K) ^ (1 / ν)) > 0` and `-(ν * r * ((K / A) ^ (1 / ν) - 1)) < 0`. The
magnitude of their ratio is `(A / K) ^ (1 / ν) < 1` for every `ν > 0`: growth just above the
threshold is slower than saturation near `K`.

## Conventions

* We take the factored form and use `ν`, `r`, `A` and `K` as parameters, rather than computing
  `A` and `K` from the birth and death coefficients. We assume `0 < ν`, `0 < r` and `0 < A < K`.
* Cell number is modeled by a nonnegative real. The right-hand side is a total real function
  using `Real.rpow` for the fractional powers. Both linearisation points are strictly positive,
  so their derivatives do not depend on the extension to negative cell numbers.
* The ratio bound is a statement about Model 1 only. The source's moving-threshold model is out of
  scope.

## Main definitions

* `alleeRhs`: the right-hand side of Model 1.

## Main results

* `alleeRhs_linearization`: the equilibrium values at `0`, `A` and `K`, the signed derivatives
  at `A` and `K`, and the exact ratio of their magnitudes and its strict upper bound of `1`.

## References

* F. Bastian, H. Alkhayuon, K. Mulchrone, M. O'Riordain, S. M. Wieczorek,
  "Cancer model with moving extinction threshold reproduces real cancer data",
  Journal of The Royal Society Interface 22(231) (2025), 20240844,
  <https://doi.org/10.1098/rsif.2024.0844>. Preprint arXiv:2506.05992, Section 2.2.2,
  equations (3) and (4), and Supplement Section 1.2, equations (8) and (9).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.AlleeExtinctionThreshold

/-- The right-hand side of the generalized Allee model for cell number `x ≥ 0`, with shape
parameter `ν`, rate parameter `r`, extinction threshold `A` and carrying capacity `K`:
`-ν ^ 2 * r * x * (1 - (x / A) ^ (1 / ν)) * (1 - (x / K) ^ (1 / ν))`. -/
noncomputable def alleeRhs (ν r A K x : ℝ) : ℝ :=
  -(ν ^ 2 * r * x * (1 - (x / A) ^ (1 / ν)) * (1 - (x / K) ^ (1 / ν)))

private theorem hasDerivAt_alleeRhs_left {ν r A K : ℝ}
    (hν : ν ≠ 0) (hA : 0 < A) (hK : 0 < K) :
    HasDerivAt (alleeRhs ν r A K) (ν * r * (1 - (A / K) ^ (1 / ν))) A := by
  have hleft : HasDerivAt (fun x : ℝ ↦ 1 - (x / A) ^ (1 / ν)) (-(1 / A * (1 / ν))) A := by
    have h := ((hasDerivAt_id' A).div_const A).rpow_const (p := 1 / ν)
      (Or.inl (div_pos hA hA).ne')
    simpa only [div_self hA.ne', Real.one_rpow, mul_one] using h.const_sub 1
  have hright := (((hasDerivAt_id' A).div_const K).rpow_const (p := 1 / ν)
    (Or.inl (div_pos hA hK).ne')).const_sub 1
  have h := (((hasDerivAt_id' A).const_mul (ν ^ 2 * r)).fun_mul hleft).fun_mul hright
  unfold alleeRhs
  convert h.neg using 1
  simp only [div_self hA.ne', Real.one_rpow, sub_self, mul_zero, zero_mul, zero_add, add_zero]
  field_simp [hν, hA.ne']

private theorem one_sub_div_inv_sub_one {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    (1 - a) / (a⁻¹ - 1) = a := by
  have h : 1 < a⁻¹ := (one_lt_inv₀ ha).mpr ha₁
  apply (div_eq_iff (sub_ne_zero.mpr h.ne')).mpr
  rw [mul_sub, mul_inv_cancel₀ ha.ne', mul_one]

/-- **Eigenvalue-ratio limitation of the generalized Allee model.** For `ν, r > 0` and
`0 < A < K`, the right-hand side `f` of Model 1 vanishes at `0`, `A` and `K`. Its derivative at
`A` is `rateA = ν * r * (1 - (A / K) ^ (1 / ν)) > 0` and its derivative at `K` is
`rateK = -(ν * r * ((K / A) ^ (1 / ν) - 1)) < 0`. The magnitude of their ratio is
`(A / K) ^ (1 / ν)`, strictly less than `1`. -/
theorem alleeRhs_linearization {ν r A K : ℝ}
    (hν : 0 < ν) (hr : 0 < r) (hA : 0 < A) (hAK : A < K) :
    let f := alleeRhs ν r A K
    let rateA := ν * r * (1 - (A / K) ^ (1 / ν))
    let rateK := -(ν * r * ((K / A) ^ (1 / ν) - 1))
    f 0 = 0 ∧ f A = 0 ∧ f K = 0 ∧
      HasDerivAt f rateA A ∧ HasDerivAt f rateK K ∧
      0 < rateA ∧ rateK < 0 ∧ |rateA / rateK| = (A / K) ^ (1 / ν) ∧ |rateA / rateK| < 1 := by
  dsimp only
  have hK := hA.trans hAK
  have hderivA := hasDerivAt_alleeRhs_left (ν := ν) (r := r) hν.ne' hA hK
  have hderivK :
      HasDerivAt (alleeRhs ν r A K) (-(ν * r * ((K / A) ^ (1 / ν) - 1))) K := by
    have hswap : alleeRhs ν r K A = alleeRhs ν r A K := by
      funext x
      unfold alleeRhs
      rw [mul_right_comm (ν ^ 2 * r * x)]
    convert hasDerivAt_alleeRhs_left (ν := ν) (r := r) hν.ne' hK hA using 1
    · exact hswap.symm
    · ring
  have hp : 0 < 1 / ν := one_div_pos.mpr hν
  have ha := div_pos hA hK
  have ha₁ := Real.rpow_lt_one ha.le ((div_lt_one hK).mpr hAK) hp
  have hb₁ := Real.one_lt_rpow ((one_lt_div hA).mpr hAK) hp
  have hνr := mul_pos hν hr
  have hrateA := mul_pos hνr (sub_pos.mpr ha₁)
  have hrateK := mul_pos hνr (sub_pos.mpr hb₁)
  have hinv : (K / A) ^ (1 / ν) = ((A / K) ^ (1 / ν))⁻¹ := by
    rw [← inv_div A K, Real.inv_rpow ha.le]
  have hratio : |ν * r * (1 - (A / K) ^ (1 / ν)) / (-(ν * r * ((K / A) ^ (1 / ν) - 1)))| =
      (A / K) ^ (1 / ν) := by
    rw [abs_div, abs_of_pos hrateA, abs_neg, abs_of_pos hrateK, mul_div_mul_left _ _ hνr.ne', hinv]
    exact one_sub_div_inv_sub_one (Real.rpow_pos_of_pos ha _) ha₁
  exact ⟨by simp [alleeRhs], by simp [alleeRhs, hA.ne'], by simp [alleeRhs, hK.ne'],
    hderivA, hderivK, hrateA, neg_lt_zero.mpr hrateK, hratio, hratio.trans_lt ha₁⟩

end Domains.Biology.CancerGenomics.AlleeExtinctionThreshold
