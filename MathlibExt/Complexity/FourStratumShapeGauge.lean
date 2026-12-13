/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Four separately normalized count strata determine heterogeneous negative-binomial shapes.**
Over finitely many labels, let $w_i$ be a label's positive baseline mass in count zero, $a_i>0$ its
shape, and $t_i>0$ its continuation parameter. To move from count $k$ to $k+1$, its mass is
multiplied by $(a_i+k)t_i/(k+1)$. Normalize over labels separately in each of counts
zero through three. If at least two shapes differ, equality of the four histograms
is equivalent to equality of all shapes, one common multiplier on the continuation
parameters and an independent common multiplier on the baseline masses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up a positive probability distribution on a
finite space. The exact normalization ambiguity for label-specific negative-binomial responses
in four separate count strata is proved here. -/
theorem four_stratum_shape_gauge {I : Type*} [Fintype I] (w a t W A T : I → ℝ)
    (pw : ∀ i, 0 < w i) (pa : ∀ i, 0 < a i) (pt : ∀ i, 0 < t i)
    (pW : ∀ i, 0 < W i) (pA : ∀ i, 0 < A i) (pT : ∀ i, 0 < T i) (i j : I) (diff : a i ≠ a j) :
    let raw := fun (w a t : I → ℝ) (k : ℕ) l => w l*(∏ b∈range k,(a l+b)*t l/(b+1))
    let Z := fun w a t k => ∑ l,raw w a t k l
    let H := fun w a t k l => raw w a t k l/Z w a t k
    ((∀ k≤3,H w a t k=H W A T k) ↔ A=a ∧ (∃ u>0,∀ l,T l=u*t l) ∧ ∃ v>0,∀ l,W l=v*w l) := by
  classical
  intro raw Z H
  have pos (w a t : I → ℝ) (h : ∀ l,0<w l) (g : ∀ l,0<a l) (v : ∀ l,0<t l) k l :
      0<raw w a t k l := by
    apply mul_pos (h l); apply prod_pos; intro b _; have := g l; have := v l; positivity
  have nz w a t (p : ∀ k l,0<raw w a t k l) k : 0<Z w a t k :=
    sum_pos (fun l _ => p k l) ⟨i,mem_univ i⟩
  have p := pos w a t pw pa pt; have q := pos W A T pW pA pT
  have n := nz _ _ _ p; have N := nz _ _ _ q
  have step (w a t : I → ℝ) k l : raw w a t (k+1) l=raw w a t k l*((a l+k)*t l/(k+1)) := by
    dsimp only [raw]; rw [prod_range_succ]; ring
  constructor
  · intro eq; let c := fun k => Z W A T k/Z w a t k
    have pc k : 0<c k := div_pos (N k) (n k)
    have rows k (hk : k≤3) l : raw W A T k l=c k*raw w a t k l := by
      have v := (div_eq_div_iff (n k).ne' (N k).ne').mp (congrFun (eq k hk) l)
      dsimp only [c]; field_simp [(n k).ne']; linear_combination -v
    let d := fun k => c (k+1)/c k
    have line k (hk : k<3) l : (A l+k)*T l=d k*((a l+k)*t l) := by
      have z := rows (k+1) (by omega) l; rw [step,step,rows k (by omega)] at z
      have de : 0<(k:ℝ)+1 := by positivity
      field_simp [de.ne'] at z; dsimp only [d]; field_simp [(pc k).ne']
      apply mul_right_cancel₀ (p k l).ne'; linear_combination z
    have zero l := line 0 (by decide) l; have one l := line 1 (by decide) l
    have two l := line 2 (by decide) l; simp only [Nat.cast_zero,add_zero] at zero
    simp only [Nat.cast_one] at one; simp only [Nat.cast_ofNat] at two
    have aff l : (d 2-2*d 1+d 0)*a l+(2*d 2-2*d 1)=0 := by
      apply mul_right_cancel₀ (pt l).ne'; linear_combination -two l+2*one l-zero l
    have vanish : d 2-2*d 1+d 0=0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr diff); linear_combination aff i-aff j
    have same : d 2=d 1 := by have z := aff i; rw [vanish] at z; linarith only [z]
    have same' : d 0=d 1 := by linarith only [same,vanish]
    have slope l : T l=d 1*t l := by have z := zero l; rw [same'] at z; linear_combination one l-z
    refine ⟨funext fun l => ?_,⟨d 1,div_pos (pc _) (pc _),slope⟩,c 0,pc 0,fun l => ?_⟩
    · apply mul_right_cancel₀ (pT l).ne'; have z := zero l
      rw [same',slope] at z; rw [slope]; linear_combination z
    · simpa only [raw,prod_range_zero,mul_one] using rows 0 (by decide) l
  · rintro ⟨rfl,⟨u,pu,ut⟩,v,pv,vw⟩ k _
    have scale k l : raw W A T k l=(v*u^k)*raw w A t k l := by
      induction k with
      | zero => simpa only [raw,prod_range_zero,mul_one,pow_zero] using vw l
      | succ k ih => rw [step,step,ih,ut,pow_succ]; ring
    have norm : Z W A T k=(v*u^k)*Z w A t k := by dsimp only [Z]; simp_rw [scale,←mul_sum]
    funext l; dsimp only [H]; rw [scale,norm]; field_simp [pv.ne',pu.ne']

end MathlibExt.Probability
