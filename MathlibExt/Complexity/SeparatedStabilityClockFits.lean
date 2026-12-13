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
open Finset Set
open scoped BigOperators

/-- **Two stability readings can allow clocks on both sides of an infeasible clock.**
A unit of Fourier energy is spread across finitely many positive degrees. Read its
noise stability at a retention and at its square. Suppose two different clocks hit the
same interior target at individual degrees, while at an intervening clock every degree
misses that target. There is a common strictly positive excess of the second reading
over the first reading squared for which both outer clocks fit but the middle does not.
The fits use positive weights at a lower, middle and higher reading, not a single parity.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, expands noise stability in the squared Fourier mass
by degree. The separated-clock ambiguity for two readings is proved here. -/
theorem separated_stability_clock_fits {N : ℕ} (r z s m : ℝ) (order : 0 < r ∧ r < z ∧ z < s ∧ s < 1)
    (j k : Fin N) (hit : r ^ (j.val + 1) = m ∧ s ^ (k.val + 1) = m)
    (span : r ^ N < m ∧ m < r ∧ s ^ N < m ∧ m < s)
    (miss : ∀ i : Fin N, z ^ (i.val + 1) ≠ m) :
    let read := fun (t : ℝ) (w : Fin N → ℝ) (n : ℕ) => ∑ i,w i*(t^(i.val+1))^n
    let fit := fun t e => ∃ w : Fin N → ℝ,(∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧
      read t w 1=m ∧ read t w 2=m^2+e
    ∃ E>0,∀ e∈Ioo (0:ℝ) E,(r<z ∧ fit r e) ∧ ¬fit z e ∧ (z<s ∧ fit s e) := by
  intro read fit
  let first : Fin N := ⟨0,Nat.zero_lt_of_lt j.isLt⟩
  let last : Fin N := ⟨N-1,by have := j.isLt; omega⟩
  have endIdx : last.val+1=N := by dsimp only [last]; have := j.isLt; omega
  have fits (t : ℝ) (i : Fin N) (H : t^(i.val+1)=m) (lo : t^N<m) (hi : m<t)
      (e : ℝ) (pe : 0<e) (small : e<(m-t^N)*(t-m)) : fit t e := by
    let L := t^N; let U := t
    have dl : 0<m-L := sub_pos.mpr lo; have du : 0<U-m := sub_pos.mpr hi
    have dx : 0<U-L := sub_pos.mpr (lo.trans hi)
    let a := e/((m-L)*(U-L)); let b := e/((U-m)*(U-L))
    have ap : 0<a := div_pos pe (mul_pos dl dx); have bp : 0<b := div_pos pe (mul_pos du dx)
    have tot : a+b=e/((m-L)*(U-m)) := by dsimp only [a,b]; field_simp; ring
    have mid : 0<1-(a+b) := sub_pos.mpr (tot ▸ (div_lt_one (mul_pos dl du)).mpr small)
    let w := fun v : Fin N => (if last=v then a else 0)+(if first=v then b else 0)+
      (if i=v then 1-(a+b) else 0)
    have sumF (f : Fin N → ℝ) : (∑ v,w v*f v)=a*f last+b*f first+(1-(a+b))*f i := by
      simp [w,add_mul,ite_mul,sum_add_distrib]
    refine ⟨w,?_,?_,?_,?_⟩
    · intro v; dsimp only [w]; split_ifs <;> linarith only [ap,bp,mid]
    · simpa using sumF (fun _ => 1)
    · dsimp only [read]; rw [sumF,endIdx,H]; dsimp only [first]; simp only [zero_add,pow_one]
      dsimp only [a,b,L,U]
      field_simp [show t-t^N≠0 from dx.ne',show m-t^N≠0 from dl.ne',
        show t-m≠0 from du.ne',dx.ne',du.ne',dl.ne']; ring
    · dsimp only [read]; rw [sumF,endIdx,H]; dsimp only [first]; simp only [zero_add,pow_one]
      dsimp only [a,b,L,U]
      field_simp [show t-t^N≠0 from dx.ne',show m-t^N≠0 from dl.ne',
        show t-m≠0 from du.ne',dx.ne',du.ne',dl.ne']; ring
  let g := fun i : Fin N => (z^(i.val+1)-m)^2
  obtain ⟨v,_,le⟩ := exists_min_image (univ : Finset (Fin N)) g ⟨j,mem_univ _⟩
  have pv : 0<g v := sq_pos_of_ne_zero (sub_ne_zero.mpr (miss v))
  refine ⟨min (g v) (min ((m-r^N)*(r-m)) ((m-s^N)*(s-m))),lt_min pv (lt_min
    (mul_pos (sub_pos.mpr span.1) (sub_pos.mpr span.2.1))
    (mul_pos (sub_pos.mpr span.2.2.1) (sub_pos.mpr span.2.2.2))),?_⟩
  intro e he; obtain ⟨small,smallR,smallS⟩ := (lt_min_iff.mp he.2).imp_right lt_min_iff.mp
  refine ⟨⟨order.2.1,fits r j hit.1 span.1 span.2.1 e he.1 smallR⟩,?_,
    order.2.2.1,fits s k hit.2 span.2.2.1 span.2.2.2 e he.1 smallS⟩
  rintro ⟨w,p,total,one,two⟩
  have lower : (∑ i,w i*(g v))≤∑ i,w i*g i := sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (le i (mem_univ _)) (p i)
  have var : (∑ i,w i*g i)=e := by
    have expand i : w i*g i=w i*(z^(i.val+1))^2-2*m*(w i*(z^(i.val+1))^1)+m^2*w i := by
      dsimp only [g]; ring
    simp_rw [expand]; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,total]
    change read z w 2-2*m*read z w 1+m^2*1=e; rw [one,two]; ring
  rw [←sum_mul,total,one_mul,var] at lower; exact small.not_ge lower

end MathlibExt.Probability
