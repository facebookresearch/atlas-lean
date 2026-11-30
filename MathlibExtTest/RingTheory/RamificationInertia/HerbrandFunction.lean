/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RamificationInertia.HerbrandFunction

/-!
# Tests for the function `i_G`

The four properties of (1.37) of Fontaine–Ouyang in the generator setting, the independence of
the generator, `i_G(σ) = ∞` for `σ` fixing the generator, and `i_G` of an inverse.
-/

open IsLocalRing IsDiscreteValuationRing

variable {A B G : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] [Group G] [MulSemiringAction G B] [SMulCommClass G A B] {x : B}

/-- Property (ii) for `i = 0`: `i_G(σ) ≥ 1` if and only if `σ` lies in the inertia group. -/
example (hx : Algebra.adjoin A {x} = ⊤) (σ : G) :
    1 ≤ iG x σ ↔ σ ∈ Ideal.inertia G (maximalIdeal B) := by
  have := le_iG_iff_mem_ramificationGroup hx 0 σ
  simpa using this

/-- Property (iii) and (iv) together: `i_G(τ σ τ⁻¹ σ) ≥ i_G(σ)`. -/
example (hx : Algebra.adjoin A {x} = ⊤) (σ τ : G) :
    iG x σ ≤ iG x (τ * σ * τ⁻¹ * σ) := by
  have h := min_iG_le_iG_mul x (τ * σ * τ⁻¹) σ
  rwa [iG_conj hx, min_self] at h

/-- An element fixing the generator has `i_G = ∞`. -/
example (σ : G) (h : σ • x = x) : iG x σ = ⊤ := by
  rw [iG_def, h, sub_self, addVal_zero]

/-- `i_G` with two generators agrees. -/
example {y : B} (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) (σ : G) :
    iG x σ = iG y σ :=
  iG_eq_iG hx hy σ

/-- `i_G(σ⁻¹ τ⁻¹) = i_G(τ σ)`. -/
example (σ τ : G) : iG x (σ⁻¹ * τ⁻¹) = iG x (τ * σ) := by
  rw [← mul_inv_rev, iG_inv]
