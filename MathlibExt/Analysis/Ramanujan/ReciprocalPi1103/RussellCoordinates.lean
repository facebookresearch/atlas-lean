/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.PeriodJetReduction
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Canonical local coordinates for the Russell modular equation -/

@[expose] public section

namespace Ramanujan1103.Selector
open Set Filter Real
open scoped Topology
noncomputable section

/-- Russell's first coordinate on the analytic period branch. -/
def coordU (x : ℝ) := Real.sqrt (x*degree29Map x)
/-- Russell's second coordinate on the analytic period branch. -/
def coordV (x : ℝ) := Real.sqrt ((1-x)*(1-degree29Map x))

private lemma sqrt_analytic_pos {x : ℝ} (h : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have hq : AnalyticAt ℝ (fun t : ℝ => t^2) (Real.sqrt x) := analyticAt_id.pow 2
  have hd : deriv (fun t : ℝ => t^2) (Real.sqrt x) ≠ 0 := by rw [(hasDerivAt_pow 2 _).deriv]; positivity
  conv_rhs => rw [← Real.sq_sqrt h.le]
  apply (analyticAt_comp_iff_of_deriv_ne_zero hq hd).mp
  apply (analyticAt_id (𝕜 := ℝ) (z := Real.sqrt x)).congr
  filter_upwards [lt_mem_nhds (Real.sqrt_pos.mpr h)] with t ht
  exact (Real.sqrt_sq ht.le).symm

private lemma coordU_analytic {x : ℝ} (h : x ∈ Ioo 0 1) : AnalyticAt ℝ coordU x := by
  have hh := mul_pos h.1 (degree29Map_spec h).1.1
  exact AnalyticAt.comp (f := fun t => t * degree29Map t) (sqrt_analytic_pos hh) (analyticAt_id.mul (degree29Map_analytic h))

private lemma coordV_analytic {x : ℝ} (h : x ∈ Ioo 0 1) : AnalyticAt ℝ coordV x := by
  have h1 : 0 < 1-x := by linarith [h.2]
  have h2 : 0 < 1-degree29Map x := by linarith [(degree29Map_spec h).1.2]
  exact AnalyticAt.comp (f := fun t => (1-t)*(1-degree29Map t)) (sqrt_analytic_pos (mul_pos h1 h2))
    ((analyticAt_const.sub analyticAt_id).mul (analyticAt_const.sub (degree29Map_analytic h)))

/-- Reparametrizing the period map by the first Russell coordinate gives both arguments and the
second Russell coordinate as analytic germs, with no implicit branch-choice assumptions. -/
theorem russell_coordinates {x : ℝ} (hx : x ∈ Ioo 0 1) (hcm : ratio x = Real.sqrt 29) :
    let u := coordU x
    ∃ A B V : ℝ → ℝ, AnalyticAt ℝ A u ∧ AnalyticAt ℝ B u ∧ AnalyticAt ℝ V u ∧
      A u = x ∧ B u = 1-x ∧ V u = u ∧
      (∀ᶠ t in 𝓝 u, t = coordU (A t) ∧ V t = coordV (A t) ∧
        t^2 = A t * B t ∧ V t^2 = (1-A t)*(1-B t) ∧ B t = degree29Map (A t)) ∧
      (fun t => ratio (B t)) =ᶠ[𝓝 u] (fun t => ratio (A t)/29) := by
  intro u
  have ha := coordU_analytic hx
  have hb := degree29Map_analytic hx
  have hu0 : 0 < u := Real.sqrt_pos.mpr (mul_pos hx.1 (degree29Map_spec hx).1.1)
  have hc := degree29Map_complement hx hcm
  have hprod := (hasDerivAt_id x).mul (degree29Map_deriv_cm hx hcm)
  have eventSq : (fun t => coordU t^2) =ᶠ[𝓝 x] (fun t => t*degree29Map t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact Real.sq_sqrt (mul_nonneg ht.1.le (degree29Map_spec ht).1.1.le)
  have h := ((ha.differentiableAt.hasDerivAt.pow 2).congr_of_eventuallyEq eventSq.symm).unique hprod
  dsimp at h
  rw [hc] at h
  have dU : deriv coordU x ≠ 0 := by intro hz; rw [hz] at h; linarith
  let A := ha.hasStrictDerivAt.localInverse coordU (deriv coordU x) x dU
  have hA : AnalyticAt ℝ A u := ha.analyticAt_localInverse dU
  have hl := ha.hasStrictDerivAt.eventually_left_inverse dU
  have hAx : A u = x := hl.self_of_nhds
  have hr : ∀ᶠ t in 𝓝 u, coordU (A t) = t := ha.hasStrictDerivAt.eventually_right_inverse dU
  let B := degree29Map ∘ A
  let V := coordV ∘ A
  have hB : AnalyticAt ℝ B u := ((hAx ▸ hb) : AnalyticAt ℝ degree29Map (A u)).comp hA
  have hV := ((hAx ▸ coordV_analytic hx) : AnalyticAt ℝ coordV (A u)).comp hA
  have hne := hA.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hAx ▸ hx : A u ∈ Ioo 0 1))
  refine ⟨A,B,V,hA,hB,hV,hAx,by dsimp [B]; rw [hAx,hc],?_,?_,?_⟩
  · change coordV (A u) = coordU x
    rw [hAx]; simp only [coordV,coordU,hc,sub_sub_cancel,mul_comm (1-x)]
  · filter_upwards [hne,hr] with t ht hr
    have ht' := (degree29Map_spec ht).1
    refine ⟨hr.symm,rfl,?_,?_,rfl⟩
    · change t^2 = A t * degree29Map (A t)
      calc t^2 = (coordU (A t))^2 := congrArg (fun w : ℝ => w^2) hr.symm
        _ = _ := Real.sq_sqrt (mul_nonneg ht.1.le ht'.1.le)
    · change Real.sqrt ((1-A t)*(1-degree29Map (A t)))^2 = _
      apply Real.sq_sqrt; apply mul_nonneg <;> linarith [ht.2,ht'.2]
  · filter_upwards [hne] with t ht; exact (degree29Map_spec ht).2

end
end Ramanujan1103.Selector
