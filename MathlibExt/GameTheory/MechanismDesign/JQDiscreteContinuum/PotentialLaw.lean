/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQPotentialUpdate
public import MathlibExt.GameTheory.MechanismDesign.JQPotentialDiminish
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.OddsRegularity

/-! # DIMINISH values and SUBROUTINE thresholds (JQ §5.3, Algorithm 3, Lemma 16)

Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763) measure a left CDF value `F` at a price `p` by the
potential `pricingPotential (fun _ => F) p = ln (1 + p (1 - F) / F)`. Algorithm 3 (DIMINISH)
lowers the potential by `∆` on `(0, ū]`; at one price the new value is `diminishCDF ∆ p F`
(`OddsRegularity`), the closed form `p F / (p e^{-∆} + (p - 1) F (1 - e^{-∆}))` of the proof of
Lemma 38. Its potential and
range are the public `pricingPotential_sub_of_le` and `mem_Icc_of_le_pricingPotential`; monotonicity
across prices and full removal are the public `monotoneOn_of_antitoneOn_pricingPotential` and
`eq_one_of_eq_pricingPotential`.

* `pricingPotential_const_nonneg`, `pricingPotential_const_one`: `Ψ ≥ 0` on `(0, 1]` and `Ψ = 0`
  at `1`;
* `gamma_le`, `le_gamma`: Lemma 16.1, `ū ≤ u ≤ γ̄ ≤ γ`.
-/

@[expose] public section

open Real Set

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant

variable {p F D : ℝ}

/-- For a price `p ≥ 0` and left CDF value `F ∈ (0, 1]`, the constant-CDF potential
`pricingPotential (fun _ => F) p` is nonnegative. -/
theorem pricingPotential_const_nonneg (hp : 0 ≤ p) (hF0 : 0 < F) (hF1 : F ≤ 1) :
    0 ≤ pricingPotential (fun _ => F) p := by
  have : 0 ≤ p * ((1 - F) / F) := mul_nonneg hp (div_nonneg (by linarith) hF0.le)
  exact Real.log_nonneg (by linarith)

/-- For any price `p`, the constant-CDF potential at `F = 1` vanishes: `pricingPotential (fun _
=> 1) p = 0`. -/
theorem pricingPotential_const_one (p : ℝ) : pricingPotential (fun _ => (1 : ℝ)) p = 0 := by
  simp [pricingPotential]

/-! ### Lemma 16.1 -/

/-- **Lemma 16.1, `γ̄ ≤ γ`.** Raising the continuum's budget by `∆ ≥ 0` lowers its threshold. -/
theorem gamma_le {γ γ' : ℝ} (hγ : 1 < γ) (hγ' : 1 < γ') (hR : R γ' = R γ + D) (hD : 0 ≤ D) :
    γ' ≤ γ := by
  by_contra h
  push Not at h
  have := strictAntiOn_R hγ hγ' h
  linarith

/-- **Lemma 16.1, `u ≤ γ̄`.** From the slack `R(γ) + Ψ(u) ≤ R(u) - δ*` at the support top,
`Ψ(u) ≥ 0` and `∆ ≤ δ*`. -/
theorem le_gamma {γ γ' u δ Ψu : ℝ} (hu : 1 < u) (hγ' : 1 < γ') (hR : R γ' = R γ + D)
    (hslack : R γ + Ψu ≤ R u - δ) (hΨ : 0 ≤ Ψu) (hDδ : D ≤ δ) : u ≤ γ' := by
  by_contra h
  push Not at h
  have := strictAntiOn_R hγ' hu h
  linarith

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
