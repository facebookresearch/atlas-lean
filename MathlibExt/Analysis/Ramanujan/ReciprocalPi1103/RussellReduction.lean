/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.GlobalPeriodIdentity
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Russell29

/-! # Reduction of Ramanujan's 1103 series to the Russell modular equation

The only hypothesis is that the explicit polynomial from Appendix I of Guillera's paper vanishes
on the real analytic degree-29 period branch. In particular there are no hypotheses about evaluation
of hypergeometric functions, selection among algebraic roots, or the multiplier and its derivatives.
-/

@[expose] public section

namespace Ramanujan1103
open Guillera1103.Russell29 Selector MathlibExt.Analysis.Ramanujan Set Filter Real
open scoped Topology

/-- The modular equation for the canonical analytic branch implies the exact `HasSum` (44). -/
theorem hasSum_ramanujan1103_of_russell_equation
    (hpoly : ∀ x ∈ Ioo (0:ℝ) 1, P (coordU x) (coordV x) = 0) :
    HasSum (fun n : ℕ => (2*Real.sqrt 2/9801) * ramanujan1103Term n) Real.pi⁻¹ := by
  have hcm : ratio alpha = Real.sqrt 29 := by
    apply analytic_point_eq_alpha_of_diagonal
    intro x hx he
    have hc := degree29Map_complement hx he
    have h := hpoly x hx
    rw [coordU,coordV,hc,sub_sub_cancel,mul_comm (1-x) x, P_diag] at h
    exact h
  have ha := alpha_in_interval
  have hI : alpha ∈ Ioo (0:ℝ) 1 := ⟨ha.1,ha.2.trans (by norm_num)⟩
  have hu : coordU alpha = u₀ := by
    rw [coordU,degree29Map_complement hI hcm]
    change Real.sqrt (α₀ * (1 - α₀)) = u₀
    rw [one_sub_α₀, α₀_mul_β₀, Real.sqrt_sq (by norm_num [u₀])]
  have hc := russell_coordinates hI hcm
  dsimp only at hc
  rw [hu] at hc
  obtain ⟨A,B,V,hA,hB,hV,au,bu,vu,hgeom,hperiod⟩ := hc
  have hn := hA.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (au ▸ hI : A u₀ ∈ Ioo 0 1))
  have hJ : RussellJet V (deriv V) A B (deriv A) (deriv B) (deriv (deriv V) u₀)
      (deriv (deriv A) u₀) (deriv (deriv B) u₀) := by
    refine ⟨vu, hV.eventually_analyticAt.mono (fun _ ht => ht.differentiableAt.hasDerivAt),
      hV.deriv.differentiableAt.hasDerivAt, ?_, hgeom.mono (fun _ h => h.2.2.1.symm),
      hgeom.mono (fun _ h => h.2.2.2.1.symm),
      hA.eventually_analyticAt.mono (fun _ ht => ht.differentiableAt.hasDerivAt),
      hB.eventually_analyticAt.mono (fun _ ht => ht.differentiableAt.hasDerivAt),
      hA.deriv.differentiableAt.hasDerivAt, hB.deriv.differentiableAt.hasDerivAt, au,
      bu.trans one_sub_α₀⟩
    filter_upwards [hgeom,hn] with t hg ht
    exact (congrArg₂ P hg.1 hg.2.1).trans (hpoly _ ht)
  have ⟨p,q⟩ := hJ.first
  have ⟨pp,qq⟩ := hJ.second
  exact hasSum_ramanujan1103_of_period_jets hA hB au bu hcm (p ▸ hJ.hαa.self_of_nhds)
    (q ▸ hJ.hβb.self_of_nhds) (pp ▸ hJ.ha) (qq ▸ hJ.hb) hperiod

/-- Russell's explicit polynomial is analytic in both of its real arguments. -/
theorem analytic_russell (z : ℝ × ℝ) : AnalyticAt ℝ (fun w : ℝ × ℝ => P w.1 w.2) z := by
  have H (l : List (ℤ × ℕ × ℕ)) : AnalyticAt ℝ (fun w : ℝ × ℝ => evalM l w.1 w.2) z := by
    induction l with
    | nil => simpa [evalM] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ => (0:ℝ)) z)
    | cons c cs ih =>
      change AnalyticAt ℝ (fun w : ℝ × ℝ => (c.1:ℝ) * w.1^c.2.1 * w.2^c.2.2 + evalM cs w.1 w.2) z
      exact (((analyticAt_const.mul (analyticAt_fst.pow _)).mul (analyticAt_snd.pow _)).add ih)
  exact H monos

/-- A single exact germ of the Russell modular equation on the true period branch suffices. -/
theorem hasSum_ramanujan1103_of_russell_germ {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 1)
    (H : ∀ᶠ x in 𝓝 x₀, P (coordU x) (coordV x) = 0) :
    HasSum (fun n : ℕ => (2*Real.sqrt 2/9801) * ramanujan1103Term n) Real.pi⁻¹ :=
  hasSum_ramanujan1103_of_russell_equation (continue_modular_equation hx₀ analytic_russell H)

end Ramanujan1103
