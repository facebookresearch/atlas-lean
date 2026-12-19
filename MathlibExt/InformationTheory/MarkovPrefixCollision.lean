/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Mean time to first disagreement of two independent binary Markov paths.**
The paths start in the same state. The probabilities of moving to one are $p$ from zero
and $q$ from one. Write $a=(1-p)^2$, $b=p^2$, $c=(1-q)^2$, $d=q^2$ and
$D=(1-a)(1-d)-bc$. The mean number of transitions up to and including the first mismatch
is $(1-d+b)/D$ from zero, and $(1-a+c)/D$ from one. For either initial state, agreement
through $n$ transitions has probability at most $\max(a+b,c+d)^n$. This concerns two
independent paths, not a choice of coupling.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.4, pp. 637–638 (Markov transitions).
Proved here: the independent prefix collision bound and the two starting-state means.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem markov_prefix_collision (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    let a := (1-p)^2; let b := p^2; let c := (1-q)^2; let d := q^2
    let S := Nat.rec (motive := fun _ => ℝ × ℝ) (1,1)
      (fun _ z => (a*z.1+b*z.2,c*z.1+d*z.2))
    let r := max (a+b) (c+d)
    let D := (1-a)*(1-d)-b*c
    r<1 ∧ 0<D ∧ (∀ n : ℕ,(S n).1 ∈ Set.Icc 0 (r^n) ∧ (S n).2 ∈ Set.Icc 0 (r^n)) ∧
      HasSum (fun n : ℕ => (S n).1) ((1-d+b)/D) ∧ HasSum (fun n : ℕ => (S n).2) ((1-a+c)/D) := by
  intro a b c d S r D
  have posA : 0 ≤ a := sq_nonneg _; have posB : 0 ≤ b := sq_nonneg _
  have posC : 0 ≤ c := sq_nonneg _; have posD : 0 ≤ d := sq_nonneg _
  have h₁ : a+b<1 := by dsimp only [a,b]; nlinarith only [mul_pos hp.1 (sub_pos.mpr hp.2)]
  have h₂ : c+d<1 := by dsimp only [c,d]; nlinarith only [mul_pos hq.1 (sub_pos.mpr hq.2)]
  have rr : r<1 := max_lt h₁ h₂
  have rn : 0≤r := (add_nonneg posA posB).trans (le_max_left _ _)
  have det : 0<D := by
    dsimp only [D]; nlinarith only [mul_pos (show 0<1-a-b by linarith) (show 0<1-d by linarith),
      mul_nonneg posB (show 0≤1-d-c by linarith)]
  have band n : (S n).1 ∈ Set.Icc 0 (r^n) ∧ (S n).2 ∈ Set.Icc 0 (r^n) := by
    induction n with
    | zero => change (1:ℝ) ∈ Set.Icc 0 (r^0) ∧ 1 ∈ Set.Icc 0 (r^0); norm_num
    | succ n ih =>
      have step (u v : ℝ) (u0 : 0≤u) (v0 : 0≤v) (row : u+v≤r) :
          u*(S n).1+v*(S n).2 ∈ Set.Icc 0 (r^(n+1)) := by
        refine ⟨add_nonneg (mul_nonneg u0 ih.1.1) (mul_nonneg v0 ih.2.1),?_⟩
        have le := add_le_add (mul_le_mul_of_nonneg_left ih.1.2 u0)
          (mul_le_mul_of_nonneg_left ih.2.2 v0)
        rw [←add_mul] at le; rw [pow_succ,mul_comm (r^n) r]
        exact le.trans (mul_le_mul_of_nonneg_right row (pow_nonneg rn _))
      exact ⟨step a b posA posB (le_max_left _ _),step c d posC posD (le_max_right _ _)⟩
  have sum := summable_geometric_of_lt_one rn rr
  have u := Summable.of_nonneg_of_le (fun n => (band n).1.1) (fun n => (band n).1.2) sum
  have v := Summable.of_nonneg_of_le (fun n => (band n).2.1) (fun n => (band n).2.2) sum
  let X := ∑' n : ℕ,(S n).1; let Y := ∑' n : ℕ,(S n).2
  have e₁ : X=1+a*X+b*Y := by
    have shift := u.tsum_eq_zero_add; change X=1+(∑' n : ℕ,(a*(S n).1+b*(S n).2)) at shift
    rw [Summable.tsum_add (u.mul_left a) (v.mul_left b),tsum_mul_left,tsum_mul_left] at shift
    dsimp only [X,Y]; linarith only [shift]
  have e₂ : Y=1+c*X+d*Y := by
    have shift := v.tsum_eq_zero_add; change Y=1+(∑' n : ℕ,(c*(S n).1+d*(S n).2)) at shift
    rw [Summable.tsum_add (u.mul_left c) (v.mul_left d),tsum_mul_left,tsum_mul_left] at shift
    dsimp only [X,Y]; linarith only [shift]
  refine ⟨rr,det,band,?_,?_⟩
  · convert u.hasSum using 1; apply Eq.symm; apply (eq_div_iff det.ne').mpr; dsimp only [D]
    linear_combination (1-d)*e₁+b*e₂
  · convert v.hasSum using 1; apply Eq.symm; apply (eq_div_iff det.ne').mpr; dsimp only [D]
    linear_combination c*e₁+(1-a)*e₂

end InformationTheory
