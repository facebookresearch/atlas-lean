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
open Set

/-- **Two tie frequencies identify the failure rates of two geometric clocks.**
Two independent clocks have failure probabilities $p,q\in(0,1)$ on every trial.
Record neither waiting time nor winner, only the fraction $a$ of pairs whose first
success falls in the same slot, and the fraction $b$ in the same two-slot block.
Then $P=(a+b/a-2)/(a+2-b/a)$ equals $pq$, and $(b/a-1)(1+P)=p+q$.
Consequently the two readings determine the unordered pair, including the case of
equal clocks. Slots and two-slot blocks both start at trial zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, describes independent biased bits. The
two-resolution inverse for coincident first-success times is proved here. -/
theorem geometric_tie_resolution_inverse (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    let m := fun r : ℝ => fun n : ℕ => (1-r)*r^n
    let fine := fun r s => ∑' n,m r n*m s n
    let coarse := fun r s => ∑' n,(m r (2*n)+m r (2*n+1))*(m s (2*n)+m s (2*n+1))
    let a := fine p q; let b := coarse p q
    let P := (a+b/a-2)/(a+2-b/a)
    0<a ∧ 0<a+2-b/a ∧ P=p*q ∧ (b/a-1)*(1+P)=p+q ∧
      ∀ r∈Ioo (0:ℝ) 1,∀ s∈Ioo (0:ℝ) 1,
        (fine r s=a ∧ coarse r s=b ↔ (r=p ∧ s=q) ∨ (r=q ∧ s=p)) := by
  intro m F G a b P
  have eval r s (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
      F r s=(1-r)*(1-s)/(1-r*s) := by
    have lt : r*s<1 := (mul_lt_mul_of_pos_right hr.2 hs.1).trans_le (by simpa using hs.2.le)
    have cell n : m r n*m s n=((1-r)*(1-s))*(r*s)^n := by dsimp only [m]; rw [mul_pow]; ring
    dsimp only [F]; simp_rw [cell]
    rw [tsum_mul_left,tsum_geometric_of_lt_one (mul_pos hr.1 hs.1).le lt]; ring
  have group r n : m r (2*n)+m r (2*n+1)=m (r^2) n := by
    dsimp only [m]; rw [pow_succ,←pow_mul]; ring
  have calcRates r s (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
      let A := F r s; let B := G r s; let z := B/A
      0<A ∧ 0<A+2-z ∧ (A+z-2)/(A+2-z)=r*s ∧ (z-1)*(1+r*s)=r+s := by
    intro A B z
    have prs := mul_pos hr.1 hs.1
    have rs : r*s<1 := (mul_lt_mul_of_pos_right hr.2 hs.1).trans_le (by simpa using hs.2.le)
    have den := sub_pos.mpr rs; have pos := add_pos one_pos prs
    have Aeq : A=(1-r)*(1-s)/(1-r*s) := eval r s hr hs
    have Ap : 0<A := Aeq ▸ div_pos (mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hs.2)) den
    have Beq : B=(1-r^2)*(1-s^2)/(1-r^2*s^2) := by
      dsimp only [B,G]; simp_rw [group]
      exact eval (r^2) (s^2) ⟨pow_pos hr.1 _,pow_lt_one₀ hr.1.le hr.2 (by decide)⟩
        ⟨pow_pos hs.1 _,pow_lt_one₀ hs.1.le hs.2 (by decide)⟩
    have zeq : z=(1+r)*(1+s)/(1+r*s) := by
      change B/A=_; rw [Aeq,Beq,show 1-r^2*s^2=(1-r*s)*(1+r*s) by ring]
      field_simp [den.ne',pos.ne',(sub_pos.mpr hr.2).ne',(sub_pos.mpr hs.2).ne']; ring
    have e : A+2-z=2*A/(1+r*s) := by rw [Aeq,zeq]; field_simp [den.ne',pos.ne']; ring
    have posD : 0<A+2-z := e ▸ div_pos (mul_pos two_pos Ap) pos
    refine ⟨Ap,posD,(div_eq_iff posD.ne').mpr ?_,?_⟩ <;> simp only [zeq,Aeq] <;>
      field_simp [den.ne',pos.ne'] <;> ring
  obtain ⟨pa,pd,prod,sum⟩ := calcRates p q hp hq
  change P=p*q at prod
  refine ⟨pa,pd,prod,by rw [prod]; exact sum,?_⟩; intro r hr s hs
  constructor
  · rintro ⟨one,two⟩; obtain ⟨_,_,pr,su⟩ := calcRates r s hr hs
    rw [one,two] at pr su
    have pair : r*s=p*q := pr.symm.trans prod
    have su' : r+s=p+q := by rw [pair] at su; exact su.symm.trans sum
    have factor : (r-p)*(r-q)=0 := by nlinarith only [pair,congrArg (fun x : ℝ => r*x) su']
    rcases mul_eq_zero.mp factor with l|l
    · left; exact ⟨sub_eq_zero.mp l,by linarith only [l,su']⟩
    · right; exact ⟨sub_eq_zero.mp l,by linarith only [l,su']⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩); · exact ⟨rfl,rfl⟩
    constructor <;> apply tsum_congr <;> intro n <;> rw [mul_comm]

end MathlibExt.Probability
