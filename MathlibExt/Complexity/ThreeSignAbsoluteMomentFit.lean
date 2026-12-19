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

/-- **One absolute and two even moments recover three unsigned sign coefficients.**
Let $a\ge b\ge c>0$ be the coefficients of independent fair signs. Measure the absolute
first moment $M$, the second moment $V$, and the fourth moment $K$. The sign of
$K-2V^2$ decides whether the largest coefficient exceeds the sum of the other two.
On that side $M$ gives the largest coefficient and the remaining squared coefficients
are recovered as a quadratic root pair. On the other side the same three readings
give a monic cubic whose roots with multiplicity are all three original coefficients.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.20, p. 37, asks about the variance of the square of a
first-level score. The three-coefficient inverse using an absolute moment is proved here. -/
theorem three_sign_absolute_moment_fit (a b c : ℝ) (pc : 0 < c) (cb : c ≤ b) (ba : b ≤ a) :
    let M := (|a+b+c|+|a+b-c|+|a-b+c|+|a-b-c|)/4
    let V := a^2+b^2+c^2; let K := a^4+b^4+c^4+6*(a^2*b^2+a^2*c^2+b^2*c^2)
    let J := (K-V^2)/4; let Q := (4*M^2-V)/2
    (K<2*V^2 ↔ b+c<a) ∧ (K=2*V^2 ↔ a=b+c) ∧
      (K≤2*V^2 → M=a ∧ ∀ t : ℝ,t^2-(V-M^2)*t+(J-M^2*(V-M^2))=(t-b^2)*(t-c^2)) ∧
      (2*V^2≤K → 2*M=a+b+c ∧ ∀ x : ℝ,
        x^3-2*M*x^2+Q*x-(Q^2-J)/(4*M)=(x-a)*(x-b)*(x-c)) := by
  intro M V K J Q; have pb := pc.trans_le cb; have pa := pb.trans_le ba
  have j : J=a^2*b^2+a^2*c^2+b^2*c^2 := by dsimp only [J,K,V]; ring
  have F : K-2*V^2=(a+b+c)*(a+b-c)*(a-b+c)*(b+c-a) := by dsimp only [K,V]; ring
  have pos : 0<(a+b+c)*(a+b-c)*(a-b+c) :=
    mul_pos (mul_pos (by linarith only [pa,pb,pc]) (by linarith only [pa,cb]))
      (by linarith only [ba,pc])
  have sign : K<2*V^2 ↔ b+c<a := by
    rw [←sub_neg,F,mul_neg_iff,or_iff_left (by simp [pos.not_gt]),and_iff_right pos,sub_neg]
  have eq : K=2*V^2 ↔ a=b+c := by
    rw [←sub_eq_zero,F,mul_eq_zero,or_iff_right pos.ne',sub_eq_zero,eq_comm]
  have val : M=(3*a+b+c+|a-b-c|)/4 := by
    dsimp only [M]; rw [abs_of_pos (by linarith only [pa,pb,pc] : 0<a+b+c),
      abs_of_pos (by linarith only [pa,cb] : 0<a+b-c),
      abs_of_pos (by linarith only [ba,pc] : 0<a-b+c)]; ring
  refine ⟨sign,eq,?_,?_⟩
  · intro small; have h : b+c≤a := by
      rcases small.lt_or_eq with l|e; exacts [(sign.mp l).le,(eq.mp e).ge]
    have m : M=a := by rw [val,abs_of_nonneg (by linarith only [h])]; ring
    refine ⟨m,fun t => ?_⟩; rw [m,j]; dsimp only [V]; ring
  · intro large; have h : a≤b+c := le_of_not_gt fun h => large.not_gt (sign.mpr h)
    have s : 2*M=a+b+c := by rw [val,abs_of_nonpos (by linarith only [h])]; ring
    have q : Q=a*b+a*c+b*c := by dsimp only [Q,V]; linear_combination (2*M+a+b+c)*s/2
    have prod : (Q^2-J)/(4*M)=a*b*c := by
      apply (div_eq_iff (show 4*M≠0 by linarith only [s,pa,pb,pc])).mpr
      rw [q,j]; linear_combination -2*a*b*c*s
    refine ⟨s,fun x => ?_⟩; rw [s,prod,q]; ring

end MathlibExt.Probability
