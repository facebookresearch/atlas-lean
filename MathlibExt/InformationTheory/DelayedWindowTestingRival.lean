/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **A one-window test of an exponential rate mixture has only two rival placements.**
Test a unit exponential against a finite nonempty mixture of exponentials of integer rates
$k_i\ge2$ with positive weights summing to one. Record only whether the waiting time falls
inside a window of fixed positive width. Write $u\in(0,1)$ for the null survival over the
width and $x\in[0,1]$ for null survival to the start (zero includes the limiting empty
window). The alternative-minus-null hit probability is
$F(x)=\sum_i w_i(1-u^{k_i})x^{k_i}-(1-u)x$. There is a unique $z\in(0,1)$ satisfying
$\sum_i k_i w_i(1-u^{k_i})z^{k_i-1}=1-u$. With equal priors and either decision label for
a hit, the best separation is $\max(F(1),-F(z))$. Only the immediate window and the delayed
window at $z$ can attain it; both do exactly when the two separations agree.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, poses tests between exponential rates.
Proved here: all optimal fixed-width one-bit gates against the faster-rate mixture.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem delayed_window_testing_rival {I : Type*} [Fintype I] [Nonempty I]
    (w : I → ℝ) (wp : ∀ i, 0 < w i) (total : ∑ i, w i = 1) (n : I → ℕ)
    (u : ℝ) (ui : u ∈ Ioo (0 : ℝ) 1) :
    let a := fun i => w i*(1-u^(n i+2))
    let F := fun x : ℝ => (∑ i,a i*x^(n i+2))-(1-u)*x
    let D := fun x : ℝ => ∑ i,a i*(n i+2:ℕ)*x^(n i+1)
    ∃ z∈Ioo (0:ℝ) 1,D z=1-u ∧ (∀ t∈Icc (0:ℝ) 1,D t=1-u → t=z) ∧
      ∀ x∈Icc (0:ℝ) 1,|F x|≤max (F 1) (-F z) ∧
        (|F x|=max (F 1) (-F z) ↔ (x=1 ∧ -F z≤F 1) ∨ (x=z ∧ F 1≤ -F z)) := by
  classical
  intro a F D
  have uk i : u^(n i+2)<u := by
    rw [pow_succ]; simpa using mul_lt_mul_of_pos_right
      (pow_lt_one₀ ui.1.le ui.2 (by omega : n i+1≠0)) ui.1
  have ap i : 0<a i := mul_pos (wp i) (sub_pos.mpr ((uk i).trans ui.2))
  have key : 1-u<∑ i,a i := by
    calc 1-u = ∑ i,w i*(1-u) := by rw [←sum_mul,total,one_mul]
         _ < _ := sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
           mul_lt_mul_of_pos_left (sub_lt_sub_left (uk i) 1) (wp i)
  have at0 : D 0=0 := by simp [D]
  have at1 : 1-u<D 1 := by
    refine key.trans_le (sum_le_sum fun i _ => ?_); simp only [one_pow,mul_one]
    have k : 1≤((n i+2:ℕ):ℝ) := by exact_mod_cast (by omega : 1≤n i+2)
    simpa using mul_le_mul_of_nonneg_left k (ap i).le
  have mono : StrictMonoOn D (Ici 0) := by
    intro x hx y _ xy; apply sum_lt_sum_of_nonempty univ_nonempty; intro i _
    apply mul_lt_mul_of_pos_left (pow_lt_pow_left₀ xy hx (by omega))
    exact mul_pos (ap i) (by positivity)
  have cont : Continuous D := by dsimp only [D]; fun_prop
  obtain ⟨z,zi,eq⟩ := intermediate_value_Icc zero_le_one cont.continuousOn
    ⟨by rw [at0]; exact sub_nonneg.mpr ui.2.le,at1.le⟩
  have zp : 0<z := lt_of_le_of_ne zi.1 (by rintro rfl; linarith only [eq,at0,ui.2])
  have zu : z<1 := lt_of_le_of_ne zi.2 (by rintro rfl; linarith only [at1,eq])
  have der x : HasDerivAt F (D x-(1-u)) x := by
    have e := HasDerivAt.fun_sum (u:=univ) (fun i _ => ((hasDerivAt_pow (n i+2) x).const_mul (a i)))
    apply (e.sub ((hasDerivAt_id x).const_mul (1-u))).congr_deriv
    simp only [D,show ∀ n : ℕ,n+2-1=n+1 by omega,Nat.cast_add,Nat.cast_ofNat,mul_one]; congr 1
    apply sum_congr rfl; intro i _; ring
  have continuous : Continuous F := by dsimp only [F]; fun_prop
  have dec : StrictAntiOn F (Icc 0 z) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous.continuousOn
    (by intro x hx; rw [interior_Icc] at hx; rw [(der x).deriv,←eq]
        exact sub_neg.mpr (mono hx.1.le zp.le hx.2))
  have inc : StrictMonoOn F (Icc z 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous.continuousOn
    (by intro x hx; rw [interior_Icc] at hx; rw [(der x).deriv,←eq]
        exact sub_pos.mpr (mono zp.le (zp.trans hx.1).le hx.1))
  have f0 : F 0=0 := by simp [F]
  have f1 : 0<F 1 := by simpa [F] using sub_pos.mpr key
  have fz : F z<0 := f0 ▸ dec ⟨le_rfl,zp.le⟩ ⟨zp.le,le_rfl⟩ zp
  refine ⟨z,⟨zp,zu⟩,eq,fun t ti v => mono.injOn ti.1 zp.le (v.trans eq.symm),?_⟩
  intro x xi; have low : F z≤F x := by
    rcases le_total x z with l|l
    · exact dec.antitoneOn ⟨xi.1,l⟩ ⟨zp.le,le_rfl⟩ l
    · exact inc.monotoneOn ⟨le_rfl,zu.le⟩ ⟨l,xi.2⟩ l
  have high : x<1 → F x<F 1 := by
    intro xu; rcases le_total x z with l|l
    · exact (dec.antitoneOn ⟨le_rfl,zp.le⟩ ⟨xi.1,l⟩ xi.1).trans_lt (by rw [f0]; exact f1)
    · exact inc ⟨l,xi.2⟩ ⟨zu.le,le_rfl⟩ xu
  have le : F x≤F 1 := by
    rcases xi.2.lt_or_eq with l|rfl
    · exact (high l).le
    · rfl
  have loeq : F x=F z → x=z := by
    intro e; rcases lt_trichotomy x z with l|q|r
    · exact (ne_of_gt (dec ⟨xi.1,l.le⟩ ⟨zp.le,le_rfl⟩ l) e).elim
    · exact q
    · exact (ne_of_gt (inc ⟨le_rfl,zu.le⟩ ⟨r.le,xi.2⟩ r) e).elim
  refine ⟨abs_le.mpr ⟨by linarith only [low,le_max_right (F 1) (-F z)],
    le.trans (le_max_left _ _)⟩,?_⟩
  constructor
  · intro h; rcases le_total 0 (F x) with p|p
    · rw [abs_of_nonneg p] at h; have h₁ : F x=F 1 := le_antisymm le (h ▸ le_max_left _ _)
      exact Or.inl ⟨xi.2.eq_of_not_lt (by intro l; exact (high l).ne h₁),
        by linarith only [h,h₁,le_max_right (F 1) (-F z)]⟩
    · rw [abs_of_nonpos p] at h; have l := le_max_right (F 1) (-F z)
      exact Or.inr ⟨loeq (by linarith only [h,l,low]),
        by linarith only [h,low,le_max_left (F 1) (-F z)]⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · rw [max_eq_left h,abs_of_pos f1]
    · rw [max_eq_right h,abs_of_neg fz]

end InformationTheory
