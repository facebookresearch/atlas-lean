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

/-- **A flat start hides a continuum of two-clock alarms until the fifth reading.**
Two independent clocks have constant survival probabilities per tick. The alarm is on if the
first is still quiet but the second has fired. Write $r$ for the first survival factor and $b$
for the product of both factors, with $0<b<r<1$. An arbitrary floor and a positive gain distort
the alarm frequency. Equal readings at ticks one and two occur precisely when $r+b=1$. On that
observed flat start take any original factor above one half and any larger rival below one.
Whatever the original floor and positive gain, the rival can match all four first positive
ticks. Every calibration matching ticks one and three agrees at exactly the first four positive
ticks; no later positive tick is blind.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Example 33.8, p. 641, discusses geometric decay in a Markov model.
Proved here: the complete follow-up horizon rule for asymmetrically gated independent clocks.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem flat_start_alarm_followup (r s : ℝ) (ord : 1 / 2 < r ∧ r < s ∧ s < 1) :
    let A:=fun (r b g c : ℝ) (n : ℕ) => c+g*(r^n-b^n)
    (∀ b∈Set.Ioo (0:ℝ) r,∀ g>0,∀ c,A r b g c 1=A r b g c 2 ↔ r+b=1) ∧
      ∀ g>0,∀ c : ℝ,
      let fit:=fun G C => A r (1-r) g c 1=A s (1-s) G C 1 ∧
        A r (1-r) g c 3=A s (1-s) G C 3;
      (∃ G>0,∃ C,fit G C) ∧ ∀ G>0,∀ C,fit G C → ∀ n : ℕ,0<n →
        (A r (1-r) g c n=A s (1-s) G C n ↔ n≤4) := by
  intro A; obtain ⟨rh,rs,su⟩:=ord
  constructor
  · intro b bi g gp c; dsimp only [A]; rw [pow_one,pow_one]; constructor
    · intro h; apply mul_left_cancel₀ (mul_pos gp (sub_pos.mpr bi.2)).ne'; linear_combination -h
    · intro h; linear_combination -g*(r-b)*h
  · intro g gp c fit
    let d:=fun x : ℝ => 2*x-1; let p:=fun x : ℝ => x*(1-x)
    let F:=fun (x : ℝ) (n : ℕ) => (x^n-(1-x)^n)/d x
    let T:=fun (x : ℝ) (n : ℕ) => x^n+(1-x)^n
    have dr : 0<d r := by dsimp [d]; linarith
    have ds : 0<d s := by dsimp [d]; linarith
    have pr : 0<p r := mul_pos (by linarith) (by linarith)
    have ps : 0<p s := mul_pos (by linarith) (by linarith)
    have law x (dx : d x≠0) n : 2*F x (n+1)=F x n+T x n ∧
        2*T x (n+1)=T x n+(d x)^2*F x n := by
      dsimp only [F,T]
      rw [pow_succ,pow_succ]; constructor <;> field_simp [dx] <;> dsimp [d] <;> ring
    have pos n : 0<F r (n+1) := by
      apply div_pos _ dr
      apply sub_pos.mpr; apply pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    have inc n : F r n≤F s n ∧ T r n≤T s n := by
      induction n with
      | zero => simp [F,T]
      | succ n ih =>
        have a:=law r dr.ne' n; have b:=law s ds.ne' n
        have nn : 0≤F r n := by cases n with | zero => simp [F] | succ k => exact (pos k).le
        have e : (d r)^2<(d s)^2 := by
          dsimp only [d]; nlinarith only [mul_pos (sub_pos.mpr rs) (show 0<r+s-1 by linarith)]
        have z:=mul_le_mul e.le ih.1 nn (sq_nonneg (d s))
        exact ⟨by linarith only [a.1,b.1,ih.1,ih.2],by nlinarith only [a.2,b.2,ih.2,z]⟩
    have strict n : F r (n+3)<F s (n+3) := by
      induction n with
      | zero =>
        have val x (dx : d x≠0) : F x 3=1-p x := by dsimp [F,p]; field_simp [dx]; dsimp [d]; ring
        change F r 3<F s 3; rw [val _ dr.ne',val _ ds.ne']; dsimp only [p]
        nlinarith only [mul_pos (sub_pos.mpr rs) (show 0<r+s-1 by linarith)]
      | succ n ih =>
        have a:=law r dr.ne' (n+3); have b:=law s ds.ne' (n+3); have t:=(inc (n+3)).2
        change F r (n+3+1)<F s (n+3+1); linarith only [a.1,b.1,ih,t]
    have delta x (dx : d x≠0) gain floor n : A x (1-x) gain floor (n+2)-A x (1-x) gain floor (n+1)=
        -(gain*d x*p x)*F x n := by dsimp only [A,F,p]; simp only [pow_succ]; field_simp [dx]; ring
    have force G C (h : fit G C) : G*d s*p s=g*d r*p r := by
      obtain ⟨u,v⟩:=h; dsimp only [A,p,d] at *; linear_combination v-u
    constructor
    · let G:=g*d r*p r/(d s*p s); have GG : 0<G := by dsimp only [G]; positivity
      have scale : G*(d s*p s)=g*d r*p r := div_mul_cancel₀ _ (mul_pos ds ps).ne'
      refine ⟨G,GG,c+g*d r-G*d s,?_,?_⟩ <;> dsimp only [A,d,p] at *
      · ring
      · linear_combination scale
    · intro G _ C h; have scale:=force G C h; let diff:=fun n => A r (1-r) g c n-A s (1-s) G C n
      have step n : diff (n+2)-diff (n+1)=g*d r*p r*(F s n-F r n) := by
        dsimp only [diff]; have y:=delta s ds.ne' G C n; rw [scale] at y
        linear_combination delta r dr.ne' g c n-y
      have few k (le : k≤2) : F s k=F r k := by
        interval_cases k <;> dsimp only [F] <;> field_simp [dr.ne',ds.ne'] <;> dsimp only [d] <;>
          ring
      have short n (np : 0<n) (le : n≤4) : diff n=0 := by
        have e1 : diff 1=0 := sub_eq_zero.mpr h.1
        have a:=step 0; have b:=step 1; have c':=step 2
        rw [few 0 (by decide),sub_self,mul_zero] at a; rw [few 1 (by decide),sub_self,mul_zero] at b
        rw [few 2 (by decide),sub_self,mul_zero] at c'
        norm_num only [Nat.reduceAdd] at a b c'; interval_cases n <;> linarith only [e1,a,b,c']
      have late n : 0<diff (n+5) := by
        have rise j : 0<diff (j+5)-diff (j+4) :=
          (step (j+3)).symm ▸ mul_pos (mul_pos (mul_pos gp dr) pr) (sub_pos.mpr (strict j))
        induction n with
        | zero =>
          have e:=short 4 (by decide) (by decide); have a:=rise 0
          norm_num only [Nat.reduceAdd] at a ⊢; linarith only [a,e]
        | succ n ih => linarith only [rise (n+1),ih]
      intro n np; rw [←sub_eq_zero]; change diff n=0 ↔ n≤4; constructor
      · intro e
        by_contra! bad; have t:=late (n-5); rw [show n-5+5=n by omega,e] at t; exact lt_irrefl _ t
      · exact short n np

end InformationTheory
