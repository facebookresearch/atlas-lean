/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Finset
open scoped BigOperators

/-- **Closest independent laws to uniform four-bit parity select one of its eight vertices.**
Write bit disagreements from a product law's modal vertex as Boolean flags. The parity
of that vertex tells whether the target occupies the even or odd flag patterns. The
minimum variation distance occurs only for an allowed modal vertex and four equal
bias magnitudes $2^{1/4}-1$. Thus no product law preserving the parity law's marginal
symmetries is optimal. All eight choices of the favored allowed vertex work.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, gives the finite variation distance. The
closest product laws for a pure four-way parity table are proved here. -/
theorem four_parity_product_projection :
    let q := sqrt (sqrt 2)-1
    let factor := fun a (s : Bool) => if s then (1:ℝ)-a else 1+a
    let L := fun (e : Bool) (a b c d : ℝ) => (∑ i : Bool,∑ j : Bool,∑ k : Bool,∑ l : Bool,
      max 0 (factor a i*factor b j*factor c k*factor d l-
        (if (i ^^ j ^^ k ^^ l)=e then 2 else 0)))/16
    ∀ e a b c d,a∈Icc (0:ℝ) 1 → b∈Icc (0:ℝ) 1 → c∈Icc (0:ℝ) 1 → d∈Icc (0:ℝ) 1 →
      (1-q^4)/2≤L e a b c d ∧
        (L e a b c d=(1-q^4)/2 ↔ e=false ∧ a=q ∧ b=q ∧ c=q ∧ d=q) := by
  intro q factor L
  have r := sq_sqrt (by norm_num : (0:ℝ)≤2)
  have u := sq_sqrt (sqrt_nonneg (2:ℝ)); have v := sqrt_nonneg (sqrt (2:ℝ))
  have q4 : (1+q)^4=2 := by dsimp only [q]; linear_combination (sqrt (sqrt 2)^2+sqrt 2)*u+r
  have pq : 0<q := by
    dsimp only [q]; by_contra! no
    nlinarith only [no,r,u,v,sqrt_nonneg (2:ℝ),
      sq_nonneg (sqrt (sqrt 2)-1),sq_nonneg (sqrt 2-1)]
  have qq : q<1 := by
    dsimp only [q]; by_contra! no
    nlinarith only [no,r,u,v,sq_nonneg (sqrt (sqrt 2)-2),sq_nonneg (sqrt 2-2)]
  intro e a b c d ha hb hc hd
  let s := fun x y : ℝ => sqrt (x*y)
  have pair x y (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
      s x y∈Icc (0:ℝ) 1 ∧ (s x y)^2=x*y ∧ (1+s x y)^2≤(1+x)*(1+y) ∧
        ((1+s x y)^2=(1+x)*(1+y) → x=y) := by
    have sq : (s x y)^2=x*y := sq_sqrt (mul_nonneg hx.1 hy.1)
    have pos : 0≤s x y := sqrt_nonneg _
    have am : 2*s x y≤x+y := by
      dsimp only [s]; rw [sqrt_mul hx.1]
      nlinarith only [sq_nonneg (sqrt x-sqrt y),sq_sqrt hx.1,sq_sqrt hy.1]
    refine ⟨⟨pos,(sq_le_sq₀ pos (by norm_num : (0:ℝ)≤1)).mp (by
      rw [sq]; nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hy.2),hx.2])⟩,
      sq,by nlinarith only [sq,am],?_⟩
    intro eq; have sum : x+y=2*s x y := by nlinarith only [eq,sq]
    have id : (x-y)^2=0 := by linear_combination (x+y+2*s x y)*sum+4*sq
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp id)
  let A := s a b; let B := s c d; let t := s A B
  have m := pair a b ha hb; have n := pair c d hc hd; have g := pair A B m.1 n.1
  have tpow : t^4=a*b*c*d := by
    change (s A B)^4=_
    rw [show (s A B)^4=((s A B)^2)^2 by ring,g.2.1,mul_pow]
    rw [m.2.1,n.2.1]; ring
  let P := (1+a)*(1+b)*(1+c)*(1+d)
  have posA : 0<(1+A)^2 := sq_pos_of_pos (by linarith only [m.1.1])
  have posB : 0<(1+B)^2 := sq_pos_of_pos (by linarith only [n.1.1])
  have chain : (1+t)^4≤(1+A)^2*(1+B)^2 := by
    calc (1+t)^4=((1+t)^2)^2 := by ring
         _ ≤ ((1+A)*(1+B))^2 := pow_le_pow_left₀ (sq_nonneg _) g.2.2.1 2
         _ = _ := by ring
  have reach : (1+A)^2*(1+B)^2≤P := by
    dsimp only [P]; rw [mul_assoc ((1+a)*(1+b))]
    exact mul_le_mul m.2.2.1 n.2.2.1 posB.le (posA.le.trans m.2.2.1)
  let H := fun i j k l => factor a i*factor b j*factor c k*factor d l
  let V := fun i j k l => if (i ^^ j ^^ k ^^ l)=e then max 0 (H i j k l-2) else 0
  let Z := ∑ i : Bool,∑ j : Bool,∑ k : Bool,∑ l : Bool,V i j k l
  have posF x (hx : x∈Icc (0:ℝ) 1) i : 0≤factor x i ∧ factor x i≤1+x := by
    cases i <;> dsimp [factor] <;> constructor <;> linarith only [hx.1,hx.2]
  have cell i j k l : 0≤H i j k l ∧ H i j k l≤P := by
    dsimp only [H,P]; constructor
    · exact mul_nonneg (mul_nonneg (mul_nonneg (posF a ha i).1 (posF b hb j).1) (posF c hc k).1)
        (posF d hd l).1
    · have pa : 0≤1+a := by linarith only [ha.1]
      have pb : 0≤1+b := by linarith only [hb.1]
      have pc : 0≤1+c := by linarith only [hc.1]
      exact mul_le_mul (mul_le_mul (mul_le_mul (posF a ha i).2 (posF b hb j).2
        (posF b hb j).1 pa) (posF c hc k).2 (posF c hc k).1 (mul_nonneg pa pb))
        (posF d hd l).2 (posF d hd l).1 (mul_nonneg (mul_nonneg pa pb) pc)
  have nv i j k l : 0≤V i j k l := by
    dsimp only [V]; split_ifs <;> first | exact le_max_left .. | rfl
  have total : 16*L e a b c d=(if e then 8*(1+t^4) else 8*(1-t^4))+Z := by
    have id i j k l : max 0 (H i j k l-(if (i ^^ j ^^ k ^^ l)=e then 2 else 0))=
        (if (i ^^ j ^^ k ^^ l)=e then 0 else H i j k l)+V i j k l := by
      dsimp only [V]; split_ifs <;> simp [(cell i j k l).1]
    dsimp only [L]
    change 16*((∑ i : Bool,∑ j : Bool,∑ k : Bool,∑ l : Bool,max 0 (H i j k l-_))/16)=_
    simp_rw [id,sum_add_distrib]; dsimp only [Z]; cases e <;> simp [H,factor,tpow] <;> ring
  have zz : 0≤Z := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    sum_nonneg fun k _ => sum_nonneg fun l _ => nv i j k l
  cases e
  case true =>
    simp only [ite_true] at total
    have high : (1-q^4)/2<L true a b c d := by
      linarith only [total,zz,pow_pos pq 4,pow_nonneg g.1.1 4]
    exact ⟨high.le,by simp [Ne.symm high.ne]⟩
  case false =>
    simp only [Bool.false_eq_true,ite_false] at total
    have one : V false false false false≤Z := by
      dsimp only [Z]; simp only [Fintype.sum_bool]
      linarith [nv false false false true,
        nv false false true false,nv false false true true,
        nv false true false false,
        nv false true false true,
        nv false true true false,
        nv false true true true,
        nv true false false false,nv true false false true,
        nv true false true false,nv true false true true,
        nv true true false false,
        nv true true false true,
        nv true true true false,
        nv true true true true]
    have overflow : P-2≤Z := (le_max_right 0 (P-2)).trans one
    let f := fun z : ℝ => 8*(1-z^4)+(1+z)^4-2
    have inc : StrictMonoOn f (Icc (0:ℝ) 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by dsimp only [f]; fun_prop)
      intro z hz; rw [interior_Icc] at hz
      have d0 := ((hasDerivAt_pow 4 z).const_sub 1).const_mul 8
      have d1 := (hasDerivAt_pow 4 (1+z)).comp z ((hasDerivAt_id z).const_add 1)
      have v := (d0.add d1).sub_const 2
      rw [show deriv f z=_ from v.deriv]; change 0<8*(-(4*z^3))+4*(1+z)^3*1
      nlinarith only [mul_pos (sub_pos.mpr hz.2) (show 0<7*z^2+4*z+1 by have := hz.1; positivity)]
    have fq : f q=8*(1-q^4) := by dsimp only [f]; rw [q4]; ring
    have high : f t≤16*L false a b c d := by
      dsimp only [f]; linarith only [total,chain,reach,overflow]
    have left (lt : t<q) : (1-q^4)/2<L false a b c d := by
      linarith only [pow_lt_pow_left₀ lt g.1.1 (by decide : 4≠0),total,zz]
    have right (lt : q<t) : (1-q^4)/2<L false a b c d := by
      have h := inc ⟨pq.le,qq.le⟩ g.1 lt; linarith only [h,fq,high]
    refine ⟨?_,⟨?_,?_⟩⟩
    · rcases lt_trichotomy t q with h|h|h
      · exact (left h).le
      · rw [h] at total; linarith only [total,zz]
      · exact (right h).le
    · intro eq; have same : t=q := by
        rcases lt_trichotomy t q with l|l|l
        · exact ((left l).ne' eq).elim
        · exact l
        · exact ((right l).ne' eq).elim
      rw [same] at total chain; rw [q4] at chain
      have tight : (1+A)^2*(1+B)^2=P :=
        le_antisymm reach (by linarith only [eq,total,overflow,chain])
      have ae : (1+A)^2=(1+a)*(1+b) := by
        by_contra! ne; have lt := lt_of_le_of_ne m.2.2.1 ne
        have v := mul_lt_mul_of_pos_right lt posB
        nlinarith only [tight,v,mul_le_mul_of_nonneg_left n.2.2.1 (posA.le.trans m.2.2.1)]
      have be : (1+B)^2=(1+c)*(1+d) := by
        by_contra! ne; have lt := lt_of_le_of_ne n.2.2.1 ne
        have v := mul_lt_mul_of_pos_left lt posA
        nlinarith only [tight,v,mul_le_mul_of_nonneg_right m.2.2.1 (posB.le.trans n.2.2.1)]
      have ab := m.2.2.2 ae; have cd := n.2.2.2 be
      have avg : (1+t)^2=(1+A)*(1+B) := by
        have eq4 : ((1+t)^2)^2=((1+A)*(1+B))^2 := by
          rw [mul_pow,show ((1+t)^2)^2=(1+t)^4 by ring,same,q4]
          nlinarith only [chain,tight,eq,total,overflow]
        exact (sq_eq_sq₀ (sq_nonneg _) (mul_nonneg (by linarith only [m.1.1])
          (by linarith only [n.1.1]))).mp eq4
      have both := g.2.2.2 avg
      have Aeq : A=a := by rw [show A=sqrt (a*b) from rfl,←ab,←sq,sqrt_sq ha.1]
      have Beq : B=c := by rw [show B=sqrt (c*d) from rfl,←cd,←sq,sqrt_sq hc.1]
      have teq : t=A := by rw [show t=sqrt (A*B) from rfl,←both,←sq,sqrt_sq m.1.1]
      exact ⟨rfl,by linarith only [same,teq,Aeq],by linarith only [same,teq,Aeq,ab],
        by linarith only [same,teq,both,Beq],by linarith only [same,teq,both,Beq,cd]⟩
    · rintro ⟨_,rfl,rfl,rfl,rfl⟩; have top : P=2 := by dsimp only [P]; linear_combination q4
      have zero i j k l : V i j k l=0 := by
        dsimp only [V]; split_ifs
        · exact max_eq_left (by linarith only [(cell i j k l).2,top])
        · rfl
      dsimp only [Z] at total; simp_rw [zero,sum_const_zero] at total
      rw [tpow] at total; linarith only [total]

end MathlibExt.Probability
