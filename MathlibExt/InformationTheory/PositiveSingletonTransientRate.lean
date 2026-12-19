/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Four equally spaced mean readings calibrate a Poisson empty/singleton meter.**
At exposure $n$, a counter has Poisson mean $\lambda n$. Its meter has an unknown baseline
and positive extra scores for counts zero and one. The mean reading has the form
$F(n)=b+(a+nh)r^n$ with $0<r<1$ and $a,h>0$. Four consecutive readings starting at zero
identify the baseline, both effective amplitudes and $r$, even when the first difference
vanishes. Conversely *any* two prescribed distinct values of $r$ allow positive gains and
positive baselines with the same first three readings, rising and then falling strictly.
Thus the three-key ambiguity is not an artifact of a flat or constant meter.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177, considers a conditional Poisson observation.
Proved here: the four-exposure calibration and prescribed-rate ambiguity of the positive meter.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem positive_singleton_transient_rate (r s : ℝ) (ri : r ∈ Set.Ioo (0 : ℝ) 1)
    (si : s ∈ Set.Ioo (0 : ℝ) 1) :
    let F := fun r b a h : ℝ => fun n : ℕ => b+(a+(n:ℝ)*h)*r^n
    (∀ b a h B A H : ℝ,0<h → 0<H → (∀ n≤3,F r b a h n=F s B A H n) →
      r=s ∧ b=B ∧ a=A ∧ h=H) ∧
      (∃ b>0,∃ B>0,∃ a>0,∃ A>0,∃ h>0,∃ H>0,(∀ n≤2,F r b a h n=F s B A H n) ∧
        F r b a h 0<F r b a h 1 ∧ F r b a h 1>F r b a h 2) := by
  intro F; let d := fun (f : ℕ → ℝ) n => f (n+1)-f n
  have root r b a h : d (F r b a h) 2-2*r*d (F r b a h) 1+r^2*d (F r b a h) 0=0 := by
    dsimp only [d,F]; push_cast; ring
  have orient r b a h : r*d (F r b a h) 0-d (F r b a h) 1=r*(1-r)*h := by
    dsimp only [d,F]; push_cast; ring
  constructor
  · intro b a h B A H hp Hp data; let f := F r b a h; let g := F s B A H
    have dg n (nn : n≤2) : d f n=d g n := by
      dsimp only [d,f,g]; rw [data (n+1) (by omega),data n (by omega)]
    have f₀ := root r b a h; have g₀ := root s B A H
    have fp := orient r b a h; have gp := orient s B A H
    change d f 2-2*r*d f 1+r^2*d f 0=0 at f₀; change d g 2-2*s*d g 1+s^2*d g 0=0 at g₀
    change r*d f 0-d f 1=_ at fp; change s*d g 0-d g 1=_ at gp
    rw [←dg 2 (by decide),←dg 1 (by decide),←dg 0 (by decide)] at g₀
    rw [←dg 0 (by decide),←dg 1 (by decide)] at gp
    have rr : r=s := by
      by_contra! ne
      have e : (r-s)*((r+s)*d f 0-2*d f 1)=0 := by linear_combination f₀-g₀
      have z := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
      nlinarith only [z,fp,gp,mul_pos (mul_pos ri.1 (sub_pos.mpr ri.2)) hp,
        mul_pos (mul_pos si.1 (sub_pos.mpr si.2)) Hp]
    subst s; have hh : h=H := by
      apply mul_left_cancel₀ (mul_pos ri.1 (sub_pos.mpr ri.2)).ne'; linarith only [fp,gp]
    have e₀ := data 0 (by decide); have e₁ := data 1 (by decide); subst H
    dsimp only [F] at e₀ e₁; norm_num at e₀ e₁
    have aa : a=A := by apply mul_right_cancel₀ (sub_pos.mpr ri.2).ne'; linear_combination e₀-e₁
    exact ⟨rfl,by linarith only [aa,e₀],aa,rfl⟩
  · let h := fun x : ℝ => (1+x)/(x*(1-x)); let a := fun x : ℝ => 2*x/(1-x)^2
    let v := 1+a r+a s; let b := fun x : ℝ => v-a x
    have vals x (xi : x∈Set.Ioo (0:ℝ) 1) : F x (b x) (a x) (h x) 0=v ∧
        F x (b x) (a x) (h x) 1=v+1 ∧ F x (b x) (a x) (h x) 2=v := by
      dsimp only [F,b,a,h]; push_cast; have p := xi.1; have u := sub_pos.mpr xi.2
      constructor <;> first | (constructor <;> field_simp <;> ring) | (field_simp; ring)
    have pa x (xi : x∈Set.Ioo (0:ℝ) 1) : 0<a x := div_pos (mul_pos (by norm_num) xi.1)
      (sq_pos_of_pos (sub_pos.mpr xi.2))
    have ph x (xi : x∈Set.Ioo (0:ℝ) 1) : 0<h x := div_pos (by linarith only [xi.1])
      (mul_pos xi.1 (sub_pos.mpr xi.2))
    have ur := vals r ri; have us := vals s si
    refine ⟨b r,by dsimp only [b,v]; linarith only [pa s si],
      b s,by dsimp only [b,v]; linarith only [pa r ri],
      a r,pa r ri,a s,pa s si,h r,ph r ri,h s,ph s si,?_,?_,?_⟩
    · intro n nn; interval_cases n
      · exact ur.1.trans us.1.symm
      · exact ur.2.1.trans us.2.1.symm
      · exact ur.2.2.trans us.2.2.symm
    · linarith only [ur.1,ur.2.1]
    · linarith only [ur.2.1,ur.2.2]

end InformationTheory
