/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JInvariantSurjective

/-!
# Tests for `MathlibExt.NumberTheory.ModularForms.JInvariantSurjective`
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane Filter

#check @PeriodPair.G_ofTau_eq_tsum_eisSummand
#check @PeriodPair.g₂_ofTau
#check @PeriodPair.g₃_ofTau
#check @PeriodPair.discriminant_ofTau
#check @PeriodPair.jInvariant_ofTau_eq_jFunction
#check @PeriodPair.jInvariant_ofTau_eq_jFunction'
#check @PeriodPair.tendsto_g₂_ofTau_atImInfty
#check @PeriodPair.tendsto_g₃_ofTau_atImInfty
#check @PeriodPair.tendsto_discriminant_ofTau_atImInfty
#check @WLight.mdifferentiable_jFunction
#check @WLight.analyticOnNhd_jFunction_comp_ofComplex
#check @WLight.continuous_jFunction
#check @WLight.jFunction_smul
#check @WLight.tendsto_norm_jFunction_atImInfty
#check @WLight.isOpen_range_jFunction
#check @WLight.isClosed_range_jFunction
#check @WLight.surjective_jFunction
#check @WLight.jFunction_image_fd
#check @PeriodPair.mdifferentiable_jInvariant_ofTau
#check @PeriodPair.tendsto_norm_jInvariant_ofTau_atImInfty
#check @PeriodPair.surjective_jInvariant_ofTau
#check @PeriodPair.exists_mem_fd_jInvariant_ofTau_eq

/-- Some lattice `ℤ + ℤτ` has $j$-invariant `0`, and some has $j$-invariant `1728`. -/
example : ∃ τ : ℍ, (PeriodPair.ofTau τ τ.im_pos.ne').jInvariant = 0 :=
  PeriodPair.surjective_jInvariant_ofTau 0

example : ∃ τ ∈ ModularGroup.fd, (PeriodPair.ofTau τ τ.im_pos.ne').jInvariant = 1728 :=
  PeriodPair.exists_mem_fd_jInvariant_ofTau_eq 1728

/-- $j(-1/\tau) = j(\tau)$ for the modular $j$-function. -/
example (τ : ℍ) : WLight.jFunction (ModularGroup.S • τ) = WLight.jFunction τ :=
  WLight.jFunction_smul _ τ

/-- For large imaginary part, $|j| > 10^6$. -/
example : ∀ᶠ τ in atImInfty, (10 : ℝ) ^ 6 < ‖WLight.jFunction τ‖ :=
  WLight.tendsto_norm_jFunction_atImInfty.eventually_gt_atTop _

/-- The value $j(i)$ computed both ways agrees. -/
example : (PeriodPair.ofTau (UpperHalfPlane.I : ℂ) UpperHalfPlane.I.im_pos.ne').jInvariant =
    WLight.jFunction UpperHalfPlane.I :=
  PeriodPair.jInvariant_ofTau_eq_jFunction _
