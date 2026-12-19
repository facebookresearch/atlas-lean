/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

private lemma calibration_KL (u v : ℝ) (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Ioo 0 1) :
    0 ≤ u*log (u/v)+(1-u)*log ((1-u)/(1-v)) ∧
      (u*log (u/v)+(1-u)*log ((1-u)/(1-v))=0 ↔ v=u) := by
  have tangent (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      0 ≤ x*log (x/y)-x+y ∧ (x*log (x/y)-x+y=0 → x=y) := by
    have e : x*log (x/y)-x+y=x*(y/x-1-log (y/x)) := by
      rw [log_div hx.ne' hy.ne',log_div hy.ne' hx.ne']; field_simp; ring
    rw [e]; refine ⟨mul_nonneg hx.le (sub_nonneg.mpr (log_le_sub_one_of_pos (div_pos hy hx))),?_⟩
    intro h; by_contra ne
    have d : y/x ≠ 1 := fun eq => ne ((div_eq_one_iff_eq hx.ne').mp eq).symm
    exact (mul_pos hx (sub_pos.mpr (log_lt_sub_one_of_pos (div_pos hy hx) d))).ne' h
  have a := tangent u v hu.1 hv.1
  have b := tangent (1-u) (1-v) (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)
  refine ⟨by linarith only [a.1,b.1],⟨fun eq => (a.2 (by linarith only [a.1,b.1,eq])).symm,?_⟩⟩
  rintro rfl; simp [hu.1.ne',(sub_pos.mpr hu.2).ne']

/-- **One certificate for ordered binary calibration under squared and logarithmic loss.**
Forecasts at the sites of a finite directed graph must be nondecreasing along its edges.
Suppose an interior feasible forecast has positive site weights and a nonnegative flow
supported on its equal-valued edges. If net outflow at each site equals the weighted
observed success rate minus the weighted forecast, this forecast uniquely minimizes both
squared and logarithmic loss over all interior feasible reports. Their excesses dominate,
respectively, the weighted squared distance and weighted binary divergence from the optimum.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.2, pp. 24–25 (divergence inequality), and §28.1 (decision loss).
Proved here: the joint ordered-calibration certificate and excess-risk bounds.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ordered_calibration_two_losses {I : Type*} [Fintype I] (w p u : I → ℝ)
    (edge : I → I → Prop) (t : I → I → ℝ) (hw : ∀ i, 0 < w i) (pos : ∀ i j, 0 ≤ t i j)
    (support : ∀ i j, t i j ≠ 0 → edge i j ∧ u i = u j)
    (balance : ∀ i, w i * (p i - u i) = ∑ j, (t i j - t j i)) :
    let ok := fun v : I → ℝ => (∀ i,v i ∈ Set.Ioo 0 1) ∧ ∀ i j,edge i j → v i ≤ v j
    let Q := fun v : I → ℝ => ∑ i,w i*(p i*(1-v i)^2+(1-p i)*(v i)^2)
    let H := fun v : I → ℝ => ∑ i,w i*(-p i*log (v i)-(1-p i)*log (1-v i))
    ok u → ∀ v, ok v → (∑ i,w i*(v i-u i)^2) ≤ Q v-Q u ∧
      (∑ i,w i*(u i*log (u i/v i)+(1-u i)*log ((1-u i)/(1-v i)))) ≤ H v-H u ∧
      (Q u=Q v ↔ v=u) ∧ (H u=H v ↔ v=u) := by
  intro ok Q H hu v hv
  have dual (f : ℝ → ℝ) (mono : MonotoneOn f (Set.Ioo 0 1)) :
      0 ≤ ∑ i,w i*(p i-u i)*(f (u i)-f (v i)) := by
    let g := fun i => f (u i)-f (v i)
    have n i j : 0 ≤ t i j*(g i-g j) := by
      by_cases zero : t i j=0
      · rw [zero,zero_mul]
      · obtain ⟨e,s⟩ := support i j zero
        dsimp only [g]; rw [s]
        exact mul_nonneg (pos _ _) (by linarith only [mono (hv.1 i) (hv.1 j) (hv.2 i j e)])
    have nn := sum_nonneg (s:=univ) fun i _ => sum_nonneg (s:=univ) fun j _ => n i j
    change 0 ≤ ∑ i,w i*(p i-u i)*g i
    simp_rw [balance,sum_mul,sub_mul,sum_sub_distrib]
    simp_rw [mul_sub,sum_sub_distrib] at nn
    rw [sum_comm (f:=fun i j => t j i*g i)]; exact nn
  let f := fun x : ℝ => log x-log (1-x)
  have logit : MonotoneOn f (Set.Ioo 0 1) := fun x hx y hy le =>
    sub_le_sub (log_le_log hx.1 le) (log_le_log (sub_pos.mpr hy.2) (sub_le_sub_left le _))
  have qcert := dual id (fun _ _ _ _ h => h); have hcert := dual f logit
  let A := fun i => w i*(v i-u i)^2
  let B := fun i => w i*(u i*log (u i/v i)+(1-u i)*log ((1-u i)/(1-v i)))
  have quad : Q v-Q u = (∑ i,A i)+2*(∑ i,w i*(p i-u i)*(u i-v i)) := by
    dsimp only [Q]; rw [←sum_sub_distrib,mul_sum,←sum_add_distrib]; apply sum_congr rfl
    intro i _; dsimp [A]; ring
  have logs : H v-H u = (∑ i,B i)+(∑ i,w i*(p i-u i)*(f (u i)-f (v i))) := by
    dsimp only [H]; rw [←sum_sub_distrib,←sum_add_distrib]; apply sum_congr rfl
    intro i _; dsimp only [B,f]
    rw [log_div (hu.1 i).1.ne' (hv.1 i).1.ne',log_div (sub_pos.mpr (hu.1 i).2).ne'
      (sub_pos.mpr (hv.1 i).2).ne']; ring
  have qle : (∑ i,A i) ≤ Q v-Q u := by
    rw [quad]
    exact le_add_of_nonneg_right (by simpa using mul_nonneg (by norm_num : (0:ℝ)≤2) qcert)
  have hle : (∑ i,B i) ≤ H v-H u := by rw [logs]; exact le_add_of_nonneg_right hcert
  have nnA i : 0 ≤ A i := mul_nonneg (hw i).le (sq_nonneg _)
  have c i := calibration_KL (u i) (v i) (hu.1 i) (hv.1 i)
  have nnB i : 0 ≤ B i := mul_nonneg (hw i).le (c i).1
  refine ⟨qle,hle,⟨?_,fun e => e ▸ rfl⟩,⟨?_,fun e => e ▸ rfl⟩⟩
  · intro e
    have z := le_antisymm (by simpa [e] using qle : (∑ i,A i) ≤ 0) (sum_nonneg fun i _ => nnA i)
    funext i; have zero := (sum_eq_zero_iff_of_nonneg (fun i _ => nnA i)).mp z i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left (hw i).ne'))
  · intro e
    have z := le_antisymm (by simpa [e] using hle : (∑ i,B i) ≤ 0) (sum_nonneg fun i _ => nnB i)
    funext i; have zero := (sum_eq_zero_iff_of_nonneg (fun i _ => nnB i)).mp z i (mem_univ _)
    exact (c i).2.mp ((mul_eq_zero.mp zero).resolve_left (hw i).ne')

end InformationTheory
