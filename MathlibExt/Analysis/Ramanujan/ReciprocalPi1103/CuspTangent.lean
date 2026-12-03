/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.AlgebraicCuspUnits

/-! # Tangent coordinates on the desingularized Russell cusp

The geometric tangent `Pᵥ∂ᵤ − Pᵤ∂ᵥ` has nonzero speed in β-coordinates near the cusp. -/

@[expose] public section

namespace Ramanujan1103.Selector
open Guillera1103.RussellCusp Guillera1103.Russell29 Filter Set Real
open scoped Topology
noncomputable section

/-- Chain rule for genuine derivatives with respect to an arbitrary parameter. -/
private lemma evalM_path (l : List (ℤ × ℕ × ℕ)) {U V : ℝ → ℝ} {u' v' x : ℝ}
    (hu : HasDerivAt U u' x) (hv : HasDerivAt V v' x) :
    HasDerivAt (fun t => evalM l (U t) (V t))
      (evalM (dU l) (U x) (V x) * u' + evalM (dV l) (U x) (V x) * v') x := by
  induction l with
  | nil => simpa [evalM,dU,dV] using hasDerivAt_const x (0:ℝ)
  | cons m l ih =>
    obtain ⟨c,i,j⟩ := m
    have h := ((((hu.pow i).const_mul (c:ℝ)).mul (hv.pow j)).add ih)
    simp only [evalM_cons] at *
    convert h using 1
    simp only [dU,dV,List.map_cons,evalM_cons,Pi.pow_apply]; push_cast; ring

/-- Derivatives of an arbitrary polynomial along `P=0` are proportional to its formal
tangent derivative. -/
theorem tangent_eq {U V : ℝ → ℝ} {x u' v' : ℝ} (hu : HasDerivAt U u' x) (hv : HasDerivAt V v' x)
    (hP : ∀ᶠ t in 𝓝 x, P (U t) (V t) = 0) (hn : evalM (dU monos) (U x) (V x) ≠ 0)
    (l : List (ℤ × ℕ × ℕ)) :
    let c := -v' / (evalM (dU monos) (U x) (V x))
    HasDerivAt (fun t => evalM l (U t) (V t)) (c *
      (evalM (dV monos) (U x) (V x) * evalM (dU l) (U x) (V x) -
       evalM (dU monos) (U x) (V x) * evalM (dV l) (U x) (V x))) x := by
  intro c
  have hev : (fun t => P (U t) (V t)) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := hP
  have hz := ((evalM_path monos hu hv).congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const x (0:ℝ))
  apply (evalM_path l hu hv).congr_deriv
  dsimp [c]; field_simp
  linear_combination evalM (dU l) (U x) (V x) * hz

private lemma pu_at_cusp : evalM (dU monos) (0:ℝ) 1 = 2^69 := by
  have d := hasDerivAt_evalM monos (hasDerivAt_const (0:ℝ) (1:ℝ))
  change HasDerivAt (fun u : ℝ => P u 1) (evalM (dU monos) 0 1 + evalM (dV monos) 0 1 * 0) 0 at d
  simp only [mul_zero,add_zero] at d
  exact d.unique hasDerivAt_P_u

private lemma evalM_cont_path (l : List (ℤ × ℕ × ℕ)) {U V : ℝ → ℝ} {x : ℝ}
    (hU : ContinuousAt U x) (hV : ContinuousAt V x) : ContinuousAt (fun t => evalM l (U t) (V t)) x :=
  ContinuousAt.comp (f := fun t => (U t,V t)) (g := fun p : ℝ × ℝ => evalM l p.1 p.2)
    ((contDiff_evalM l (n := 1)).continuous.continuousAt) (hU.prodMk hV)

private lemma eval_pos_near (l : List (ℤ × ℕ × ℕ)) {U V : ℝ → ℝ}
    (hU : ContinuousAt U 0) (hV : ContinuousAt V 0) (u0 : U 0 = 0) (v0 : V 0 = 1)
    (h : 0 < evalM l (0:ℝ) 1) : ∀ᶠ t in 𝓝 (0:ℝ), 0 < evalM l (U t) (V t) :=
  (evalM_cont_path l hU hV).eventually (lt_mem_nhds (show 0 < evalM l (U 0) (V 0) by rwa [u0,v0]))

private theorem v_at_cusp {A : ℝ → ℝ} (ha : AnalyticAt ℝ A 0) (ha0 : A 0 = 0)
    (hda : deriv A 0 = 0) :
    let V := fun x => Real.sqrt ((1-A x)*(1-x))
    AnalyticAt ℝ V 0 ∧ deriv V 0 = -1/2 := by
  intro V
  let w := fun x : ℝ => (1-A x)*(1-x)
  have hAw : AnalyticAt ℝ w 0 := (analyticAt_const.sub ha).mul (analyticAt_const.sub analyticAt_id)
  have hw0 : w 0 = 1 := by simp [w,ha0]
  have hsa : AnalyticAt ℝ Real.sqrt (w 0) := by
    rw [hw0]
    have hq : AnalyticAt ℝ (fun t : ℝ => t^2) 1 := analyticAt_id.pow 2
    have hd : deriv (fun t : ℝ => t^2) 1 ≠ 0 := by rw [(hasDerivAt_pow 2 _).deriv]; norm_num
    have he := (analyticAt_comp_iff_of_deriv_ne_zero (g := Real.sqrt) hq hd).mp (by
      apply (analyticAt_id (𝕜 := ℝ) (z := 1)).congr
      filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
      exact (Real.sqrt_sq ht.le).symm)
    simpa using he
  have hdw : HasDerivAt w (-1) 0 := by
    have hz := ((ha.differentiableAt.hasDerivAt.const_sub 1).mul ((hasDerivAt_id (0:ℝ)).const_sub 1))
    change HasDerivAt w _ 0 at hz
    simpa [hda,ha0] using hz
  have hs : HasDerivAt Real.sqrt (1/2) (w 0) := by
    rw [hw0]; simpa using Real.hasDerivAt_sqrt (show (1:ℝ) ≠ 0 by norm_num)
  have deriv_eq : HasDerivAt V ((1/2)*(-1)) 0 := hs.comp 0 hdw
  exact ⟨AnalyticAt.comp (f := w) hsa hAw,deriv_eq.deriv.trans (by ring)⟩

set_option maxRecDepth 1024 in
/-- Near `x=0⁺` the second coordinate has nonzero derivative and `Pᵤ` stays positive. -/
theorem cusp_tangent_regular {A : ℝ → ℝ} (ha : AnalyticAt ℝ A 0) (ha0 : A 0 = 0)
    (hda : deriv A 0 = 0) :
    let U := fun x => Real.sqrt (A x*x)
    let V := fun x => Real.sqrt ((1-A x)*(1-x))
    ∀ᶠ x in 𝓝 (0:ℝ), 0 < evalM (dU monos) (U x) (V x) ∧ deriv V x < 0 := by
  intro U V
  have hc : ContinuousAt U 0 := Real.continuous_sqrt.continuousAt.comp (ha.continuousAt.mul continuousAt_id)
  have hv : AnalyticAt ℝ V 0 ∧ deriv V 0 = -1/2 := v_at_cusp ha ha0 hda
  obtain ⟨hV,hvd⟩ := hv
  have hV0 : V 0 = 1 := by simp [V,ha0]
  have hU0 : U 0 = 0 := by simp [U,ha0]
  have hp₀ : 0 < evalM (dU monos) (0:ℝ) 1 := pu_at_cusp.symm ▸ (show (0:ℝ)<2^69 by norm_num)
  exact (eval_pos_near (dU monos) hc hV.continuousAt hU0 hV0 hp₀).and
    (hV.deriv.continuousAt.eventually (gt_mem_nhds (show deriv V 0 < 0 by rw [hvd]; norm_num)))

end
end Ramanujan1103.Selector
