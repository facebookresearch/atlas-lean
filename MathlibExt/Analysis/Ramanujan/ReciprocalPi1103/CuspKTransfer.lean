/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.TangentArithmeticBridge
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.AlgebraicODEReduction

/-!
# From the tangent polynomial identity to the Russell `K` equation on the cusp

`tangentVanishing` states that `RussellK` vanishes, on the real zero set of Russell's polynomial
`P`, at the tangent iterates of the sum and product coordinates. `cusp_K_of_tangent` lifts this
to `K = 0` for the ordinary derivatives of `A + x` and `A x` along the cusp branch.
-/

@[expose] public section

namespace Ramanujan1103.Selector
open Filter Set Real Legendre14 Guillera1103.Russell29
open scoped Topology
noncomputable section

/-- The particular polynomial identity to certify in the quotient by Russell's polynomial. -/
def tangentVanishing : Prop := ∀ p q : ℝ, P p q = 0 → RussellK (sumCoord p q) (prodCoord p q)
  (tangentOp sumCoord p q) (tangentOp (tangentOp sumCoord) p q) (tangentOp (tangentOp (tangentOp sumCoord)) p q)
  (tangentOp prodCoord p q) (tangentOp (tangentOp prodCoord) p q) (tangentOp (tangentOp (tangentOp prodCoord)) p q) = 0

private lemma sqrt_analytic_pt {y : ℝ} (hy : 0 < y) : AnalyticAt ℝ Real.sqrt y := by
  let s := Real.sqrt y
  have he : s^2 = y := Real.sq_sqrt hy.le
  have hq : AnalyticAt ℝ (fun t : ℝ => t^2) s := analyticAt_id.pow 2
  have hd : deriv (fun t : ℝ => t^2) s ≠ 0 := by rw [(hasDerivAt_pow 2 _).deriv]; dsimp [s]; positivity
  rw [← he]; apply (analyticAt_comp_iff_of_deriv_ne_zero hq hd).mp
  apply (analyticAt_id (𝕜 := ℝ) (z := s)).congr
  filter_upwards [lt_mem_nhds (show 0 < s from Real.sqrt_pos.mpr hy)] with t ht
  exact (Real.sqrt_sq ht.le).symm

private lemma cusp_deriv_zero {A : ℝ → ℝ} (hA : AnalyticAt ℝ A 0) (A0 : A 0 = 0)
    (hn : Tendsto (fun t => A t/t^29) (𝓝[>] 0) (𝓝 ((64:ℝ)^28)⁻¹)) : deriv A 0 = 0 := by
  have ht := hA.differentiableAt.hasDerivAt.tendsto_slope_zero_right
  have H : Tendsto (fun t : ℝ => t^28) (𝓝[>] 0) (𝓝 0) := by
    have tid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 (0:ℝ)) := continuousAt_id.continuousWithinAt.tendsto
    simpa using tid.pow 28
  have hv := hn.mul H
  rw [mul_zero] at hv
  apply tendsto_nhds_unique ht (hv.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0:ℝ) < t := ht
  simp only [zero_add,A0,sub_zero,smul_eq_mul]; field_simp

set_option maxRecDepth 1024 in
/-- Lift `K=0` in the quotient by `P` to `K=0` for ordinary derivatives of `A+x,A*x`. -/
theorem cusp_K_of_tangent (hs : IsListPoly sumCoord) (hu : IsListPoly prodCoord)
    (hs1 : IsListPoly (tangentOp sumCoord)) (hu1 : IsListPoly (tangentOp prodCoord))
    (hs2 : IsListPoly (tangentOp (tangentOp sumCoord))) (hu2 : IsListPoly (tangentOp (tangentOp prodCoord)))
    (hK : tangentVanishing) {A : ℝ → ℝ} (ha : AnalyticAt ℝ A 0) (A0 : A 0 = 0)
    (hP : ∀ᶠ x in 𝓝[>] (0:ℝ), P (Real.sqrt (A x*x)) (Real.sqrt ((1-A x)*(1-x))) = 0 ∧ 0 < A x ∧ A x < 1)
    (hn : Tendsto (fun t => A t/t^29) (𝓝[>] 0) (𝓝 ((64:ℝ)^28)⁻¹)) :
    let S := fun x => A x+x
    let T := fun x => A x*x
    ∀ᶠ x in 𝓝[>] (0:ℝ), RussellK (S x) (T x) (deriv S x) (deriv (deriv S) x) (deriv (deriv (deriv S)) x)
      (deriv T x) (deriv (deriv T) x) (deriv (deriv (deriv T)) x) = 0 := by
  intro S T
  let U := fun x => Real.sqrt (A x*x)
  let V := fun x => Real.sqrt ((1-A x)*(1-x))
  have reg := cusp_tangent_regular ha A0 (cusp_deriv_zero ha A0 hn)
  obtain ⟨b,⟨hb,hb1⟩,he⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (show (0:ℝ)<1 by norm_num)).mp hP
  filter_upwards [Ioo_mem_nhdsGT hb, nhdsWithin_le_nhds reg, nhdsWithin_le_nhds ha.eventually_analyticAt] with x hx hr ha'
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans_le hb1⟩
  have posU := mul_pos (he hx).2.1 hx.1
  have posV : 0 < (1-A x)*(1-x) := mul_pos (by linarith [(he hx).2.2]) (by linarith [hx'.2])
  have hU : AnalyticAt ℝ U x := AnalyticAt.comp (f := fun t => A t*t) (sqrt_analytic_pt posU) (ha'.mul analyticAt_id)
  have hV : AnalyticAt ℝ V x := AnalyticAt.comp (f := fun t => (1-A t)*(1-t)) (sqrt_analytic_pt posV)
    ((analyticAt_const.sub ha').mul (analyticAt_const.sub analyticAt_id))
  have near : ∀ᶠ t in 𝓝 x, t ∈ Ioo (0:ℝ) b := isOpen_Ioo.mem_nhds hx
  have HPx : ∀ᶠ t in 𝓝 x, P (U t) (V t) = 0 := near.mono (fun t ht => (he ht).1)
  have eS : (fun t => sumCoord (U t) (V t)) =ᶠ[𝓝 x] S := by
    filter_upwards [near] with t ht
    dsimp [S,U,V,sumCoord]
    rw [Real.sq_sqrt (mul_nonneg (he ht).2.1.le ht.1.le),Real.sq_sqrt (mul_nonneg (by linarith [(he ht).2.2]) (by linarith [ht.2]))]; ring
  have eT : (fun t => prodCoord (U t) (V t)) =ᶠ[𝓝 x] T := by
    filter_upwards [near] with t ht
    exact Real.sq_sqrt (mul_nonneg (he ht).2.1.le ht.1.le)
  have hreg : evalM (dU monos) (U x) (V x) ≠ 0 := hr.1.ne'
  have H := K_along_regular_arc (U := U) (V := V) (x := x) hs hu hs1 hu1 hs2 hu2 hK hU hV HPx hreg
  dsimp only at H
  rwa [eS.eq_of_nhds,eT.eq_of_nhds,eS.deriv_eq,eT.deriv_eq,eS.deriv.deriv_eq,eT.deriv.deriv_eq,
    eS.deriv.deriv.deriv_eq,eT.deriv.deriv.deriv_eq] at H

end
end Ramanujan1103.Selector
