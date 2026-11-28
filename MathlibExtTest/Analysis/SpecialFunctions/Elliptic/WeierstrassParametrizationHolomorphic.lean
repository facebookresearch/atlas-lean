/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassParametrizationHolomorphic

/-!
# Tests for the local biholomorphy of the Weierstrass parametrization

Compile-time checks of the local charts: $\wp$ off the lattice and the half periods, $\wp'$ at the
half periods, and $\wp/\wp'$ at the lattice points.
-/

@[expose] public section

open scoped ContDiff Manifold

#check @Complex.isLocalDiffeomorphAt_of_analyticAt
#check @PeriodPair.analyticAt_weierstrassP_prod
#check @PeriodPair.hasDerivAt_weierstrassP
#check @PeriodPair.deriv_derivWeierstrassP
#check @PeriodPair.deriv_derivWeierstrassP_ne_zero
#check @PeriodPair.isLocalDiffeomorphAt_weierstrassP
#check @PeriodPair.isLocalDiffeomorphAt_derivWeierstrassP
#check @PeriodPair.analyticAt_chartAtInfinity
#check @PeriodPair.hasDerivAt_weierstrassP_div_derivWeierstrassP
#check @PeriodPair.deriv_weierstrassP_div_derivWeierstrassP
#check @PeriodPair.isLocalDiffeomorphAt_weierstrassP_div_derivWeierstrassP
#check @PeriodPair.analyticOrderAt_inv_derivWeierstrassP
#check @PeriodPair.inv_derivWeierstrassP_eq
#check @PeriodPair.curve_nonsingular
#check @PeriodPair.isLocalDiffeomorphAt_chart

/-- The identity of `ℂ` is a local biholomorphism at `0`. -/
example : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℂ ↦ z) 0 :=
  Complex.isLocalDiffeomorphAt_of_analyticAt analyticAt_id (by simp)

/-- $\wp'$ is a local biholomorphism at the half period $\omega_1/2$. -/
example (L : PeriodPair) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω L.derivWeierstrassP (L.ω₁ / 2) :=
  L.isLocalDiffeomorphAt_derivWeierstrassP L.ω₁_div_two_notMem_lattice
    (by rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice)

/-- $\wp''(\omega_2/2) \ne 0$. -/
example (L : PeriodPair) : deriv L.derivWeierstrassP (L.ω₂ / 2) ≠ 0 :=
  L.deriv_derivWeierstrassP_ne_zero L.ω₂_div_two_notMem_lattice
    (by rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice)

/-- The coordinate $x/y$ is a local biholomorphism at the period $\omega_1$. -/
example (L : PeriodPair) : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω
    (fun z ↦ L.weierstrassP z / L.derivWeierstrassP z) L.ω₁ :=
  L.isLocalDiffeomorphAt_weierstrassP_div_derivWeierstrassP L.ω₁_mem_lattice

/-- $1/\wp'$ has a zero of order $3$ at $0$. -/
example (L : PeriodPair) : analyticOrderAt (fun z ↦ (L.derivWeierstrassP z)⁻¹) 0 = 3 :=
  L.analyticOrderAt_inv_derivWeierstrassP L.lattice.zero_mem

/-- The derivative of $\wp/\wp'$ at $0$ is $-1/2$. -/
example (L : PeriodPair) : deriv (fun z ↦ L.weierstrassP z / L.derivWeierstrassP z) 0 = -1 / 2 :=
  L.deriv_weierstrassP_div_derivWeierstrassP L.lattice.zero_mem
