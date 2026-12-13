/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **A sharp band tests two consecutive doubling ratios of a relaxation-cycle swing.**
Switch a scalar response repeatedly between two equilibria. Encode each phase's retention
$r\in(0,1)$ by its contrast $(1-r)/(1+r)$. For phase contrasts $u,v$ the reciprocal
steady-state swing, up to a common positive gain, is $W(u,v)=1/u+1/v$. Doubling both dwell
times replaces each contrast $s$ by $D(s)=2s/(1+s^2)$. At three dyadic dwell scales record
twice the ratio of successive reciprocal swings minus one, giving $A$ and then $B$.
For $0<A<1$, the second reading fits exactly when $2A/(1+A^2)<B\le4A/(1+A)^2$.
The lower endpoint is not attainable; equality at the upper endpoint characterizes equal
phase retentions. Neither an absolute amplitude nor the assignment of phases is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660, poses identification for a dynamical system.
Proved here: the exact feasibility band for three reciprocal swing readings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem dyadic_swing_calibration_band (A B : ℝ) (ai : A ∈ Ioo (0 : ℝ) 1) :
    let D := fun u : ℝ => 2*u/(1+u^2); let W := fun u v : ℝ => 1/u+1/v
    let R := fun u v => 2*W (D u) (D v)/W u v-1
    let fit := fun u v => u∈Ioo (0:ℝ) 1 ∧ v∈Ioo (0:ℝ) 1 ∧ R u v=A ∧ R (D u) (D v)=B
    ((∃ u v,fit u v) ↔ 2*A/(1+A^2)<B ∧ B≤4*A/(1+A)^2) ∧
      ∀ u v,fit u v → (B=4*A/(1+A)^2 ↔ u=v) := by
  intro D W R fit; have ap := ai.1; have au := ai.2
  have pos u (up : 0<u) : 0<D u := div_pos (by positivity) (by positivity)
  have form u v (up : 0<u) (vp : 0<v) : R u v=u*v := by
    have dn : 0<1/u+1/v := add_pos (one_div_pos.mpr up) (one_div_pos.mpr vp)
    dsimp only [R,W,D]; field_simp; ring
  have second u v (up : 0<u) (vp : 0<v) : R (D u) (D v)=4*(u*v)/((1+u^2)*(1+v^2)) := by
    rw [form _ _ (pos u up) (pos v vp)]; dsimp only [D]; field_simp; ring
  have data u v (p : fit u v) : u*v=A ∧ B=4*A/((1+u^2)*(1+v^2)) := by
    have h := p.2.2.1; rw [form _ _ p.1.1 p.2.1.1] at h
    exact ⟨h,by rw [←p.2.2.2,second _ _ p.1.1 p.2.1.1,h]⟩
  have ends u v (f : fit u v) : 2*A/(1+A^2)<B ∧ B≤4*A/(1+A)^2 ∧ (B=4*A/(1+A)^2 ↔ u=v) := by
    obtain ⟨prod,b⟩ := data u v f; have u₀ := f.1.1; have v₀ := f.2.1.1
    have u₁ := f.1.2; have v₁ := f.2.1.2
    rw [b,←prod]; have g := mul_pos
      (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (by rw [abs_of_pos u₀]; exact u₁)))
      (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (by rw [abs_of_pos v₀]; exact v₁)))
    have p : 0<2*(u*v) := by positivity
    have k := mul_nonneg p.le (sq_nonneg (u-v)); refine ⟨?_,?_,?_⟩
    · apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith only [mul_pos p g]
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith only [k]
    · constructor
      · intro h; have eq := (div_eq_div_iff (by positivity) (by positivity)).mp h
        have z : (4*(u*v))*(u-v)^2=0 := by linear_combination -eq
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (by positivity)))
      · rintro rfl; field_simp
  refine ⟨⟨?_,?_⟩,fun u v h => (ends u v h).2.2⟩
  · rintro ⟨u,v,f⟩; exact ⟨(ends u v f).1,(ends u v f).2.1⟩
  · rintro ⟨l,h⟩; let s := sqrt A
    have sp : 0<s := sqrt_pos.mpr ap; have sq : s^2=A := sq_sqrt ap.le
    have su : s<1 := by nlinarith only [sq,au,sq_nonneg (s-1),sp]
    let F := fun z : ℝ => -(4*A/((1+z^2)*(1+(A/z)^2)))
    have cont : ContinuousOn F (Icc s 1) := by
      intro z hz; have zp := sp.trans_le hz.1; dsimp only [F]; apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    have e₁ : F s= -(4*A/(1+A)^2) := by
      have a : A/s=s := (div_eq_iff sp.ne').mpr (by linarith only [sq])
      dsimp only [F]; rw [a,sq]; ring
    have e₂ : F 1= -(2*A/(1+A^2)) := by dsimp only [F]; rw [div_one]; norm_num; field_simp; ring
    obtain ⟨u,ui,hit⟩ := intermediate_value_Icc su.le cont
      (show -B∈Icc (F s) (F 1) from ⟨e₁ ▸ neg_le_neg h,e₂ ▸ (neg_lt_neg l).le⟩)
    have up := sp.trans_le ui.1
    have uu : u<1 := lt_of_le_of_ne ui.2 (by rintro rfl; linarith only [hit,e₂,l])
    have vs : A/u≤s := (div_le_iff₀ up).mpr
       (by nlinarith only [sq,mul_nonneg sp.le (sub_nonneg.mpr ui.1)])
    have vp := div_pos ap up; have uv : u*(A/u)=A := by field_simp
    refine ⟨u,A/u,⟨up,uu⟩,⟨vp,vs.trans_lt su⟩,by rw [form _ _ up vp,uv],?_⟩
    rw [second _ _ up vp,uv]; exact neg_injective hit

end InformationTheory
