/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.PotentialLaw
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Preprocessing

/-! # From the input instance to inequality (31) and near-optimality (JQ §5.1–5.2, Lemma 15)

Algorithm 1 of Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763) dilates each buyer's virtual
value CDF by `1 + ε` and truncates at `u* = R⁻¹(ε)`. Its Fact 6.2 turns this into the
value-CDF comparison `F_i((1 + ε) p) ≤ F_i*(p)`. From that comparison, the (P1)-feasibility of the
input (constraint (C2) in potential form, `∑ Ψ(x, F_i) ≤ R(x)` for `x > 1`) and `F_i* = 1` above
`u*`, this file derives the premises the preprocessing lemmas take:

* `pricingPotential_le_dilate`: one buyer, `Ψ(p, F*) ≤ Ψ((1 + ε) p, F)`;
* `ineq31_of_dilation`: inequality (31), `Ψ*(p) ≤ R((1 + ε) p)` on `(1, u*]`, for the actual
  total potential `Ψ*(p) = ∑ Ψ(p, F_i*(p))`, together with `Ψ*(u*) ≥ 0` and `Ψ* = 0` above `u*`;
* `lemma13_of_dilation`: Lemma 13 and the feasibility of `Cont(γ*) ∪ {F*}` for these potentials.

The value comparison (Fact 6.2) is a premise: it relates the value and virtual-value CDFs of the
dilated instance and is not proved here.
-/

@[expose] public section

open Real Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant

/-- One buyer: for `ε ≥ 0`, `p ≥ 0`, and `0 < F ≤ Fs ≤ 1`, the dilated buyer's potential
`pricingPotential (fun _ => Fs) p` is at most `pricingPotential (fun _ => F) ((1 + ε) * p)`. -/
theorem pricingPotential_le_dilate {ε p F Fs : ℝ} (hε : 0 ≤ ε) (hp : 0 ≤ p) (hF0 : 0 < F)
    (hFFs : F ≤ Fs) (hFs1 : Fs ≤ 1) :
    pricingPotential (fun _ => Fs) p ≤ pricingPotential (fun _ => F) ((1 + ε) * p) := by
  have hFs0 : 0 < Fs := hF0.trans_le hFFs
  have h1 : (1 - Fs) / Fs ≤ (1 - F) / F := by rw [div_le_div_iff₀ hFs0 hF0]; nlinarith
  have h2 : 0 ≤ (1 - Fs) / Fs := div_nonneg (by linarith) hFs0.le
  have h3 : p * ((1 - Fs) / Fs) ≤ (1 + ε) * p * ((1 - F) / F) :=
    mul_le_mul (by nlinarith) h1 h2 (by nlinarith)
  simp only [pricingPotential]
  exact Real.log_le_log (by nlinarith [mul_nonneg hp h2]) (by linarith)

/-- The sum `∑ i ∈ s, pricingPotential (fun _ => F i p) p` of buyer `i`'s `pricingPotential` at
`p` using its left CDF value `F i p`. -/
noncomputable def totalPotential {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (p : ℝ) : ℝ :=
  ∑ i ∈ s, pricingPotential (fun _ => F i p) p

variable {ι : Type*} {s : Finset ι} {F Fs : ι → ℝ → ℝ} {ε : ℝ}

/-- **Inequality (31) and the support facts from the input instance.** Assume `ε > 0`, constraint
(C2) for the input (`totalPotential s F x ≤ R x` for `x > 1`), positive CDF values `F i x > 0` for
`x > 1`, the dilation comparison `F i ((1 + ε) * p) ≤ Fs i p ≤ 1` for `p > 1` (Fact 6.2), and
`Fs i p = 1` above `u* = R⁻¹(ε)`. Then `totalPotential s Fs` satisfies inequality (31),
`totalPotential s Fs p ≤ R ((1 + ε) * p)` for `p ∈ (1, u*]`, is nonnegative at `u*`, and vanishes
above `u*`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019); arXiv:1811.00763v1 (constraint (C2),
Fact 6.2, inequality (31)). -/
theorem ineq31_of_dilation (hε : 0 < ε) (hC2 : ∀ x, 1 < x → totalPotential s F x ≤ R x)
    (hF0 : ∀ i ∈ s, ∀ x, 1 < x → 0 < F i x)
    (hdil : ∀ i ∈ s, ∀ p, 1 < p → F i ((1 + ε) * p) ≤ Fs i p ∧ Fs i p ≤ 1)
    (htop : ∀ i ∈ s, ∀ p, Rinv ε < p → Fs i p = 1) :
    (∀ p ∈ Ioc 1 (Rinv ε), totalPotential s Fs p ≤ R ((1 + ε) * p)) ∧
      0 ≤ totalPotential s Fs (Rinv ε) ∧ ∀ p, Rinv ε < p → totalPotential s Fs p = 0 := by
  have hu := one_lt_Rinv hε
  refine ⟨fun p hp => ?_, ?_, fun p hp => ?_⟩
  · have hp1 : 1 < p := hp.1
    have hx : 1 < (1 + ε) * p := by nlinarith
    refine (Finset.sum_le_sum fun i hi => ?_).trans (hC2 _ hx)
    exact pricingPotential_le_dilate hε.le (by linarith) (hF0 i hi _ hx) (hdil i hi p hp1).1
      (hdil i hi p hp1).2
  · refine Finset.sum_nonneg fun i hi => ?_
    have hx : 1 < (1 + ε) * Rinv ε := by nlinarith
    exact pricingPotential_const_nonneg (by linarith) ((hF0 i hi _ hx).trans_le (hdil i hi _ hu).1)
      (hdil i hi _ hu).2
  · exact Finset.sum_eq_zero fun i hi => by rw [htop i hi p hp, pricingPotential_const_one]

/-- **Dilation cutoff bounds and hybrid feasibility.** Under `0 < ε < 1` and the hypotheses of
`ineq31_of_dilation`: `ε²/16 ≤ δ* ≤ ε/2`, `u* < γ* ≤ 33/ε²`, and `Cont(γ*) ∪ {Fs}` satisfies
constraint (C2) at every price `p > 1`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1,
§5.1, Lemma 13 (Appendix E.1) states `ε²/32 ≤ δ* ≤ ε/2` and `u* ≤ γ* ≤ 33/ε²`; the stronger
bounds `ε²/16 ≤ δ*` and `u* < γ*` proved here come from `slackParam_ge` and `uStar_lt_gammaStar`
in `Preprocessing.lean`. -/
theorem lemma13_of_dilation (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC2 : ∀ x, 1 < x → totalPotential s F x ≤ R x) (hF0 : ∀ i ∈ s, ∀ x, 1 < x → 0 < F i x)
    (hdil : ∀ i ∈ s, ∀ p, 1 < p → F i ((1 + ε) * p) ≤ Fs i p ∧ Fs i p ≤ 1)
    (htop : ∀ i ∈ s, ∀ p, Rinv ε < p → Fs i p = 1) :
    ε ^ 2 / 16 ≤ slackParam ε (totalPotential s Fs) ∧
      slackParam ε (totalPotential s Fs) ≤ ε / 2 ∧
      Rinv ε < Rinv (slackParam ε (totalPotential s Fs)) ∧
      Rinv (slackParam ε (totalPotential s Fs)) ≤ 33 / ε ^ 2 ∧
      ∀ p, 1 < p → R (max p (Rinv (slackParam ε (totalPotential s Fs)))) +
        totalPotential s Fs p ≤ R p := by
  obtain ⟨h31, h0, hz⟩ := ineq31_of_dilation hε0 hC2 hF0 hdil htop
  exact ⟨slackParam_ge hε0 hε1 h31, slackParam_le hε0 hε1 h31 h0,
    uStar_lt_gammaStar hε0 hε1 h31 h0, (gammaStar_le hε0 hε1 h31).2,
    fun p hp => hybrid_feasible hε0 hε1 h31 h0 hz hp⟩

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
