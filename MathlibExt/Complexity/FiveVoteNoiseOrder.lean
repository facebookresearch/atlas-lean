/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

private theorem fiveVoteMean (a b c d e : ℝ) :
    let E := fun (u : ℝ) (f : ℝ → ℝ) => ((1+u)*f 1+(1-u)*f (-1))/2
    let M := fun a b c d e => E a fun x => E b fun y => E c fun z => E d fun w =>
      E e fun v => if 0<x+y+z+w+v then (1:ℝ) else -1
    8*M a b c d e=3*(a+b+c+d+e)-(a*b*(c+d+e)+(a+b)*(c*d+c*e+d*e)+c*d*e)+3*a*b*c*d*e := by
  intro E M; dsimp only [M,E]; norm_num; ring

private theorem fiveVoteRate (M : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (form : ∀ a b c d e, 8 * M a b c d e = 3 * (a + b + c + d + e) -
      (a * b * (c + d + e) + (a + b) * (c * d + c * e + d * e) + c * d * e) +
        3 * a * b * c * d * e)
    (a b c d e : ℝ) (non : a * b * c * d * e ≠ 0) :
    let T := a*b*(c+d+e)+(a+b)*(c*d+c*e+d*e)+c*d*e; let P := a*b*c*d*e
    let agree := fun r : ℝ => M (r*a) (r*b) (r*c) (r*d) (r*e)=r*M a b c d e
    (∀ r∈Ioo (0:ℝ) 1,agree r ↔ r^2=T/(3*P)-1) ∧
      ((∃! r,r∈Ioo (0:ℝ) 1 ∧ agree r) ↔ T/P∈Ioo (3:ℝ) 6) := by
  intro T P agree
  have gap r : 8*(M (r*a) (r*b) (r*c) (r*d) (r*e)-r*M a b c d e)=
      r*(1-r^2)*(T-3*P*(1+r^2)) := by
    dsimp only [T,P]; linear_combination form (r*a) (r*b) (r*c) (r*d) (r*e)-r*form a b c d e
  have pn : P≠0 := non
  have dn : 3*P≠0 := mul_ne_zero (by norm_num) pn
  have test r (hr : r∈Ioo (0:ℝ) 1) : agree r ↔ r^2=T/(3*P)-1 := by
    have p : 0<r*(1-r^2) := mul_pos hr.1 (by
      nlinarith only [mul_pos (sub_pos.mpr hr.2) (add_pos one_pos hr.1)])
    constructor
    · intro eq; have z := gap r; rw [eq,sub_self,mul_zero] at z
      have v := (mul_eq_zero.mp z.symm).resolve_left p.ne'
      apply eq_sub_iff_add_eq.mpr; apply (eq_div_iff dn).mpr; linear_combination -v
    · intro eq; have w := (eq_div_iff dn).mp (eq_sub_iff_add_eq.mp eq)
      have z := gap r; dsimp only [agree]
      have v : T-3*P*(1+r^2)=0 := by linear_combination -w
      rw [v,mul_zero] at z; linarith only [z]
  have rel : T/P=3*(T/(3*P)-1)+3 := by rw [div_mul_eq_div_div]; ring
  refine ⟨test,⟨?_,?_⟩⟩
  · rintro ⟨r,⟨hr,a⟩,_⟩; have z := (test r hr).mp a
    constructor
    · linarith only [z,rel,sq_pos_of_pos hr.1]
    · nlinarith only [z,rel,mul_pos (sub_pos.mpr hr.2) (add_pos one_pos hr.1)]
  · intro h; let v := T/(3*P)-1; have pv : 0<v := by dsimp only [v]; linarith only [rel,h.1]
    have small : v<1 := by dsimp only [v]; linarith only [rel,h.2]
    have eq := sq_sqrt pv.le; have r : sqrt v∈Ioo (0:ℝ) 1 :=
      ⟨sqrt_pos.mpr pv,by nlinarith only [eq,small,sqrt_nonneg v,sq_nonneg (sqrt v-1)]⟩
    refine ⟨sqrt v,⟨r,(test _ r).mpr eq⟩,fun z h => ?_⟩
    have e := (test z h.1).mp h.2; exact (sqrt_sq h.1.1.le) ▸ congrArg sqrt e

/-- **Five biased votes can make noise before and after majority agree at one interior rate.**
Let five independent signs have nonzero means. Apply a sign channel of attenuation $r$
either independently to the five votes before taking majority, or to the majority sign
afterwards. Write $T$ for the sum of all triple products of the means and $P$ for their
fivefold product. An attenuation strictly between zero and one gives equal expected
outputs exactly when $r^2=T/(3P)-1$. An interior match exists precisely for
$3<T/P<6$, and is then unique. This comparison concerns population means, not the
pointwise commutation of operators.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, defines odd majority, and Definition 2.46, p. 55,
introduces cube noise. The exceptional interior agreement of input and output noise at a
heterogeneous five-vote population is proved here. -/
theorem five_vote_noise_order (a b c d e : ℝ) (non : a * b * c * d * e ≠ 0) :
    let E := fun (u : ℝ) (f : ℝ → ℝ) => ((1+u)*f 1+(1-u)*f (-1))/2
    let M := fun a b c d e => E a fun x => E b fun y => E c fun z => E d fun w =>
      E e fun v => if 0<x+y+z+w+v then (1:ℝ) else -1
    let T := a*b*(c+d+e)+(a+b)*(c*d+c*e+d*e)+c*d*e; let P := a*b*c*d*e
    let agree := fun r : ℝ => M (r*a) (r*b) (r*c) (r*d) (r*e)=r*M a b c d e
    (∀ r∈Ioo (0:ℝ) 1,agree r ↔ r^2=T/(3*P)-1) ∧
      ((∃! r,r∈Ioo (0:ℝ) 1 ∧ agree r) ↔ T/P∈Ioo (3:ℝ) 6) := by
  intro E M; exact fiveVoteRate M fiveVoteMean a b c d e non

end MathlibExt.Probability
