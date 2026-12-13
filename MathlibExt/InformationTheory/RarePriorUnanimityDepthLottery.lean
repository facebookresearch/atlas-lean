/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **A lottery over unanimity depths protects decisions against a grid of unknown prior odds.**
Each independent vote is correct with probability $1/2<p<1$ given either of two states. Write
$q=1-p$. Record only a unanimous label or an abstention. The odds of the more likely state are
$(p/q)^j$, with integer $0\le j\le n+2$ and $n$ any natural number. Pick the depth before the
prior index is disclosed; the final decision uses that prior and minimizes error probability.
Score the reduction in error relative to always guessing the more likely state, divided by the
best reduction achievable by picking the depth for that prior. A zero-depth panel scores zero.
The greatest guaranteed score over finite depth lotteries is $v=1/(1+(n+1)pq)$. One winner
uses depth $n+3$ with probability $v$, and each depth from one through $n+1$ with probability
$pqv$. Every winning lottery has zero mass outside depths one through $n+3$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.3, p. 122, sets up decisions between two hypotheses.
Proved here: a competitive design for prior-blind unanimous panels and its support bound.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem rare_prior_unanimity_depth_lottery (n : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    let q:=1-p; let c:=p*q; let v:=1/(1+((n:ℝ)+1)*c)
    let G:=fun (j k : ℕ)=>max 0 (p^k-(p/q)^j*q^k)/(p^j*(p-q))
    (∀ j : ℕ, IsGreatest (Set.range (G j)) 1) ∧ 0<v ∧ v+((n:ℝ)+1)*(c*v)=1 ∧
      (∀ j≤n+2,v*G j (n+3)+c*v*∑ i∈range (n+1),G j (i+1)=v) ∧
      ∀ {I : Type*} [Fintype I] (w : I → ℝ) (k : I → ℕ), (∀ i,0≤w i) → (∑ i,w i)=1 →
        ∀ e : ℝ,(∀ j≤n+2,e≤∑ i,w i*G j (k i)) → e≤v ∧
          (e=v → ∀ i,0<w i → 1≤k i ∧ k i≤n+3) := by
  intro q c v G; obtain ⟨pl,pu⟩:=hp
  have pp : 0<p := by linarith
  have qp : 0<q := sub_pos.mpr pu
  have pq : q<p := by dsimp [q]; linarith
  have cp : 0<c := mul_pos pp qp
  let h:=fun k : ℕ=>(p^k-q^k)/(p-q)
  have hzero : h 0=0 := by simp [h]
  have hone : h 1=1 := by simp [h,sub_ne_zero.mpr pq.ne']
  have hpos k (hk : 0<k) : 0<h k := div_pos (sub_pos.mpr (pow_lt_pow_left₀ pq qp.le hk.ne'))
    (sub_pos.mpr pq)
  have recn k : c*h k=h (k+1)-h (k+2) := by
    dsimp only [c,h]; rw [←sub_div]; field_simp; simp only [pow_succ]; dsimp only [q]; ring
  have htwo : h 2=1 := by have a:=recn 0; rw [hzero,zero_add,hone] at a; linarith
  have dec k : h (k+2)≤h (k+1) := by
    have nn : 0≤h k := by
      rcases Nat.eq_zero_or_pos k with e|e
      · simp [e,hzero]
      · exact (hpos _ e).le
    linarith only [recn k,mul_nonneg cp.le nn]
  have cap k : h k≤1 := by
    cases k with
    | zero => rw [hzero]; norm_num
    | succ k =>
      induction k with
      | zero => exact hone.le
      | succ k ih => exact (dec k).trans ih
  have strict k (hk : 3≤k) : h k<1 := by
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hk
    have r:=recn (1+l); have t:=mul_pos cp (hpos (1+l) (by omega))
    have eq : 3+l=1+l+2 := by omega
    rw [eq]; linarith only [r,t,cap (1+l+1)]
  have reduce j k : G j k=h (k-j) := by
    rcases le_total j k with le|le
    · obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le le
      simp only [G,Nat.add_sub_cancel_left,pow_add,div_pow]
      have eq : p^j*p^s-p^j/q^j*(q^j*q^s)=p^j*(p^s-q^s) := by field_simp
      rw [eq,max_eq_right (mul_nonneg (pow_nonneg pp.le _)
        (sub_nonneg.mpr (pow_le_pow_left₀ qp.le pq.le _)))]; dsimp [h]; field_simp
    · have k0 : k-j=0 := Nat.sub_eq_zero_of_le le; rw [k0,hzero]; dsimp [G]
      suffices cut : p^k≤(p/q)^j*q^k by rw [max_eq_left (sub_nonpos.mpr cut)]; simp
      have ratio : 1≤p/q := (one_le_div qp).mpr pq.le
      have powle:=pow_le_pow_right₀ ratio le
      have e:=mul_le_mul_of_nonneg_right powle (pow_nonneg qp.le k)
      simpa [div_pow,qp.ne'] using e
  have down i k : c*h (k-(i+2))=h (max 1 (k-(i+1)))-h (max 1 (k-i)) := by
    by_cases l : i+2≤k
    · convert recn (k-(i+2)) using 2 <;> congr 1 <;> omega
    · rw [show k-(i+2)=0 by omega,show max 1 (k-(i+1))=1 by omega,
        show max 1 (k-i)=1 by omega,hzero]; ring
  have roll l k : h (max 1 k)+c*(∑ i∈range l,h (k-(i+2)))=h (max 1 (k-l)) := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ,mul_add,←add_assoc,ih,down]; ring
  let col:=fun k=>G 0 k+c*(∑ i∈range (n+1),G (i+2) k)
  have colInfo k : col k≤1 ∧ (col k=1 → 1≤k ∧ k≤n+3) := by
    dsimp only [col]; simp_rw [reduce]; rw [Nat.sub_zero]
    rcases Nat.eq_zero_or_pos k with e|pos
    · subst k; simp [hzero]
    · have r:=roll (n+1) k; rw [max_eq_right pos] at r; rw [r]
      refine ⟨cap _,fun e=>⟨pos,?_⟩⟩; by_contra! bad
      exact (strict (max 1 (k-(n+1))) (by omega)).ne e
  have forward i j : c*h (i+1-j)=h (max 1 (i+2-j))-h (max 1 (i+3-j)) := by
    by_cases l : j ≤ i+1
    · convert recn (i+1-j) using 2 <;> congr 1 <;> omega
    · rw [show i+1-j=0 by omega,show max 1 (i+2-j)=1 by omega,
        show max 1 (i+3-j)=1 by omega,hzero]; ring
  have row l j : h (max 1 (l+2-j))+c*(∑ i∈range l,h (i+1-j))=1 := by
    induction l with
    | zero =>
      simp only [zero_add,sum_range_zero,mul_zero,add_zero]; rcases eq_or_ne j 0 with e|e
      · simp [e,htwo]
      · rw [show max 1 (2-j)=1 by omega,hone]
    | succ l ih =>
      rw [sum_range_succ,mul_add,forward]; change h (max 1 (l+3-j))+_=_
      linarith only [ih]
  have den : 0<1+((n:ℝ)+1)*c := by positivity
  have unit : v*(1+((n:ℝ)+1)*c)=1 := div_mul_cancel₀ _ den.ne'
  refine ⟨?_,div_pos one_pos den,by linarith only [unit],?_,?_⟩
  · intro j; refine ⟨⟨j+1,?_⟩,?_⟩
    · rw [reduce,show j+1-j=1 by omega,hone]
    · rintro _ ⟨k,rfl⟩; rw [reduce]; exact cap _
  · intro j hj; simp_rw [reduce]; have r:=row (n+1) j
    rw [max_eq_right (show 1≤n+1+2-j by omega)] at r
    linear_combination v*r
  · intro I _ w k nn mass e guarantee
    let score:=fun j=>∑ i,w i*G j (k i)
    have dual : ∑ i,w i*col (k i)=score 0+c*∑ j∈range (n+1),score (j+2) := by
      dsimp only [col,score]; simp_rw [mul_add]; rw [sum_add_distrib]; congr 1
      calc
        ∑ i,w i*(c*∑ j∈range (n+1),G (j+2) (k i)) =
            ∑ i,∑ j∈range (n+1),c*(w i*G (j+2) (k i)) := by
              apply sum_congr rfl; intro i _
              rw [←mul_assoc,Finset.mul_sum]; apply sum_congr rfl; intro j _; ring
        _ = ∑ j∈range (n+1),∑ i,c*(w i*G (j+2) (k i)) := sum_comm
        _ = _ := by simp only [Finset.mul_sum]
    have lower : ∑ j∈range (n+1), e ≤ ∑ j∈range (n+1),score (j+2) :=
      Finset.sum_le_sum fun j hj=>guarantee _ (by have b:=Finset.mem_range.mp hj; omega)
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at lower
    have floor : e*(1+((n:ℝ)+1)*c)≤∑ i,w i*col (k i) := by
      rw [dual]; nlinarith only [guarantee 0 (by omega),mul_le_mul_of_nonneg_left lower cp.le]
    have ceiling : ∑ i,w i*col (k i)≤1 := by
      rw [←mass]; exact sum_le_sum fun i _=>mul_le_of_le_one_right (nn i) (colInfo _).1
    refine ⟨(le_div_iff₀ den).mpr (floor.trans ceiling),?_⟩; intro ev i wi
    have eq : ∑ i,w i*col (k i)=1 := by rw [ev,unit] at floor; exact le_antisymm ceiling floor
    have zero : (∑ i,w i*(1-col (k i)))=0 := by
      simp_rw [mul_sub,mul_one]; rw [sum_sub_distrib,mass,eq,sub_self]
    have zs:=(sum_eq_zero_iff_of_nonneg
      (fun i _=>mul_nonneg (nn i) (sub_nonneg.mpr (colInfo _).1))).mp zero
    have z:=zs i (mem_univ _); have hit:=(mul_eq_zero.mp z).resolve_left wi.ne'
    exact (colInfo _).2 (by linarith)

end InformationTheory
