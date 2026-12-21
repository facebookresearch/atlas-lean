/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory intervalIntegral

/-- **A rare upper-tail bit ceases to be optimal when trend and curvature must both survive.**
For uniform input on $[-1,1]$, a bit has fixed positive-report length $0<l<1$ (probability
$l/2$). Score its two absolute centered moments against $x$ and $x^2-1/3$, multiplying the
second by $b>0$ before taking the smaller. Moments use unnormalized length throughout.
Keeping the top $l$ units gives trend $A=l(2-l)/2$ and curvature $B=l(2-l)(1-l)/3$.
This bit is globally optimal among fractional encoders exactly when $2b(1-l)\ge3$.
Below that threshold a bit supported on two separated tails strictly improves the score.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.62, p. 190, poses compression for regression.
Proved here: the critical importance of curvature for a one-tail code at a fixed rare quota.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem balanced_bit_trend_curvature_frontier (l b : ℝ)
    (li : l ∈ Ioo (0 : ℝ) 1) (bp : 0 < b) :
    let J := fun (f : ℝ → ℝ) => ∫ x in (-1:ℝ)..1,f x
    let U := fun (f : ℝ → ℝ) => J (fun x => x*f x)
    let C := fun (f : ℝ → ℝ) => J (fun x => (x^2-1/3)*f x)
    let ok := fun (f : ℝ → ℝ) => J f=l ∧ (∀ x,f x∈Icc (0:ℝ) 1) ∧
      IntervalIntegrable f volume (-1) 1 ∧ IntervalIntegrable (fun x => x*f x) volume (-1) 1
    let A := l*(2-l)/2; let B := l*(2-l)*(1-l)/3
    (∀ f,ok f → min |U f| (b*|C f|)≤min A (b*B)) ↔ 3≤2*b*(1-l) := by
  intro J U C ok A B
  let d := 2-l; let lp := li.1; have dp : 0<d := by dsimp only [d]; linarith only [li.2]
  have au : 0<A := by dsimp only [A]; positivity
  have bu : 0<B := by dsimp only [B]; have u := sub_pos.mpr li.2; positivity
  have crit : A≤b*B ↔ 3≤2*b*(1-l) := by
    dsimp only [A,B]; have k := mul_pos lp dp
    constructor <;> intro h <;> by_contra! n
    · nlinarith only [h,mul_pos k (sub_pos.mpr n)]
    · nlinarith only [n,mul_nonneg k.le (sub_nonneg.mpr h)]
  let mid := fun s : ℝ => (Ioc s (s+d)).indicator (fun _ => (1:ℝ))
  let F := fun s x : ℝ => 1-mid s x
  have ind (f : ℝ → ℝ) (s : ℝ) (c : Continuous f) :
      IntervalIntegrable ((Ioc s (s+d)).indicator f) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ)≤1)).mp
      (c.intervalIntegrable _ _)).indicator measurableSet_Ioc
  have fint s : IntervalIntegrable (F s) volume (-1) 1 :=
    (continuous_const.intervalIntegrable _ _).sub (ind _ s continuous_const)
  have area (s : ℝ) (lo : -1≤s) (hi : s+d≤1) (f : ℝ → ℝ) (hc : Continuous f) :
      J (fun x => f x*F s x)=J f-∫ x in s..s+d,f x := by
    have ma : ∀ x, f x*mid s x=(Ioc s (s+d)).indicator f x := by
      intro x; by_cases h : x∈Ioc s (s+d) <;> simp [mid,h]
    have ae : ∀ x, f x*F s x=f x-(Ioc s (s+d)).indicator f x := by
      intro x; dsimp only [F]; rw [mul_sub,mul_one,ma]
    dsimp only [J]; simp_rw [ae]; rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (ind _ _ hc)]
    congr 1; rw [integral_of_le (by norm_num),integral_of_le (by linarith only [dp]),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc lo hi)]
  have profile s (lo : -1≤s) (hi : s+d≤1) : ok (F s) ∧
      U (F s)= -d*(s+d/2) ∧ C (F s)=d*(1/3-d^2/12-(s+d/2)^2) := by
    have c : Continuous (fun x : ℝ => x^2-1/3) := by fun_prop
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
    · have e := area s lo hi (fun _ => 1) continuous_const
      simp [J] at e ⊢; dsimp only [d] at e; linarith only [e]
    · intro x; by_cases h : x∈Ioc s (s+d) <;> simp [F,mid,h]
    · exact fint s
    · exact (fint s).continuousOn_mul continuous_id.continuousOn
    · rw [show U (F s)=_ from area s lo hi id continuous_id]
      dsimp only [J,id]; rw [integral_id,integral_id]; ring
    · rw [show C (F s)=_ from area s lo hi _ c]; dsimp only [J]
      simp only [intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun x : ℝ => x^2)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),integral_pow,intervalIntegral.integral_const,
        smul_eq_mul]; ring
  constructor
  · intro all; rw [←crit]; by_contra! neg
    let e := min (l/2) ((A-b*B)/(2*d))
    have ep : 0<e := lt_min (by positivity) (div_pos (sub_pos.mpr neg) (by positivity))
    have el : e≤l/2 := min_le_left _ _
    have ed : e*(2*d)≤A-b*B := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have lo : -1≤ -1+e := by linarith
    have hi : -1+e+d≤1 := by dsimp only [d]; linarith
    obtain ⟨yes,u,c⟩ := profile _ lo hi; have q := all _ yes; rw [min_eq_right neg.le,u,c] at q
    have ug : b*B< -d*(-1+e+d/2) := by dsimp only [d,A] at *; nlinarith only [ed,neg]
    have cg : B<d*(1/3-d^2/12-(-1+e+d/2)^2) := by
      have t := mul_pos (mul_pos dp ep) (by linarith only [lp,el] : 0<l-e)
      dsimp only [B,d] at t ⊢; linarith only [t]
    exact (not_lt_of_ge q) (lt_min (ug.trans_le (le_abs_self _))
      (mul_lt_mul_of_pos_left (cg.trans_le (le_abs_self _)) bp))
  · intro k f hf; rw [min_eq_left (crit.mpr k)]; apply (min_le_left _ _).trans
    have bound (sign : ℝ) (z : ℝ) (s : ℝ) (lo : -1≤s) (hi : s+d≤1)
        (point : ∀ x∈Ioo (-1:ℝ) 1,(sign*x-z)*f x≤(sign*x-z)*F s x) : sign*U f≤sign*U (F s) := by
      obtain ⟨yes,_,_⟩ := profile s lo hi
      have law (v : ℝ → ℝ) (vv : ok v) :
          (∫ x in (-1:ℝ)..1,sign*x*v x-z*v x)=sign*U v-z*l := by
        simp_rw [mul_assoc]
        rw [intervalIntegral.integral_sub (vv.2.2.2.const_mul _) (vv.2.2.1.const_mul _),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]; rw [←vv.1]
      have h := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (-1:ℝ)≤1)
        ((hf.2.2.2.const_mul sign).sub (hf.2.2.1.const_mul z))
        ((yes.2.2.2.const_mul sign).sub (yes.2.2.1.const_mul z))
        (fun x hx => show sign*(x*f x)-z*f x≤sign*(x*F s x)-z*F s x by linarith only [point x hx])
      simp_rw [←mul_assoc] at h; rw [law _ hf,law _ yes] at h; linarith only [h]
    have h₁ : 1-d≤1 := by linarith only [dp]
    have h₂ : -1≤1-d := by dsimp only [d]; linarith only [lp]
    have h₃ : -1+d≤1 := by linarith only [h₂]
    have upper := bound 1 (-1+d) (-1) le_rfl h₃ (by
      intro x hx; dsimp only [F,mid]; by_cases q : x≤ -1+d
      · rw [indicator_of_mem (show x∈Ioc (-1:ℝ) (-1+d) from ⟨hx.1,q⟩)]
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr q) (hf.2.1 x).1]
      · rw [indicator_of_notMem (show x∉Ioc (-1:ℝ) (-1+d) from fun t => q t.2)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge q))
          (sub_nonneg.mpr (hf.2.1 x).2)])
    have lower := bound (-1) (d-1) (1-d) h₂ (by linarith) (by
      intro x hx; dsimp only [F,mid]; by_cases q : x≤1-d
      · rw [indicator_of_notMem (show x∉Ioc (1-d) (1-d+d) from fun t => (not_lt_of_ge q) t.1)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr (hf.2.1 x).2)]
      · rw [indicator_of_mem (show x∈Ioc (1-d) (1-d+d) from
          ⟨lt_of_not_ge q,by linarith only [hx.2]⟩)]
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge q))
          (hf.2.1 x).1])
    rw [(profile _ le_rfl h₃).2.1] at upper
    rw [(profile (1-d) h₂ (by linarith)).2.1] at lower
    dsimp only [A,d] at upper lower ⊢
    exact abs_le.mpr ⟨by linarith only [lower],by linarith only [upper]⟩

end InformationTheory
