/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace HalfSystemTies

private def H (m : ℕ) := Finset.Icc 1 m
private lemma posOdd {a : ℕ} (h : Odd a) : 0<a := by obtain ⟨k,rfl⟩ := h; omega
private lemma half {a : ℕ} (h : Odd a) : a=2*(a/2)+1 := by obtain ⟨k,rfl⟩ := h; omega
/-- The sum of the integer parts of the first half of the positive multiples of b/a. -/
@[expose] public def sum (a b : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 (a/2),b*i/a
/-- The analogous sum with doubled numerators and the same half-system. -/
@[expose] public def twice (a b : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 (a/2),2*b*i/a
private lemma multCard (h m : ℕ) : ((H m).filter (h∣·)).card=m/h := by
  rw [←Nat.card_multiples']; congr 1; ext i
  simp only [H,Finset.mem_filter,Finset.mem_Icc,Finset.mem_range]; omega
private lemma canc {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) (i : ℕ) :
    a∣b*i ↔ a/(a.gcd b)∣i := by
  let g := a.gcd b; let A := a/g; let B := b/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left b ha
  have x : g*A=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have y : g*B=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have cop : A.Coprime B := Nat.coprime_div_gcd_div_gcd gp
  change a∣b*i ↔ A∣i; rw [←x,←y,mul_assoc,Nat.mul_dvd_mul_iff_left gp]; exact cop.dvd_mul_left
private lemma count (a b k : ℕ) (ha : 0 < a) (hb : 0 < b) (_hk : 0 < k) :
    ((H (a/k)).filter fun i => a∣b*i).card=a.gcd b/k := by
  let g := a.gcd b; let A := a/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left b ha
  have x : g*A=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have ap : 0<A := by
    apply Nat.pos_of_ne_zero; intro e; rw [e,mul_zero] at x; omega
  simp_rw [canc ha hb]; rw [multCard,Nat.div_div_eq_div_mul,mul_comm k]
  change a/(A*k)=g/k; rw [←Nat.div_div_eq_div_mul,←x,Nat.mul_div_cancel _ ap]
private lemma row {a b i : ℕ} (oa : Odd a) (_ob : Odd b) (hi : i ∈ H (a / 2)) :
    b*i/a=∑ j ∈ H (b/2),if a*j≤b*i then 1 else 0 := by
  have ap := posOdd oa; have I := (Finset.mem_Icc.mp hi).2
  have bound : b*i/a≤b/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have h := Nat.div_mul_le_self (b*i) a
    have lhs : 2*i≤a := by omega
    have := Nat.mul_le_mul_left b lhs
    apply (Nat.le_of_mul_le_mul_right (c:=a) _ ap)
    nlinarith only [h,this, Nat.mul_le_mul_right 2 h]
  rw [Finset.sum_boole]; have e : (H (b/2)).filter (fun j => a*j≤b*i)=H (b*i/a) := by
    ext j
    simp only [H,Finset.mem_filter,Finset.mem_Icc,←Nat.le_div_iff_mul_le ap,mul_comm a j]; omega
  rw [e]; simp [H]
private lemma tieRow {a b i : ℕ} (oa : Odd a) (ob : Odd b) (hi : i ∈ H (a / 2)) :
    (∑ j ∈ H (b/2),if a*j=b*i then (1:ℕ) else 0)=if a∣b*i then 1 else 0 := by
  have ap := posOdd oa; have bp := posOdd ob; obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
  by_cases h : a∣b*i
  · obtain ⟨k,e⟩ := h
    have kn : 0<k := by
      by_contra! k0; have := Nat.mul_pos bp lo; rw [e,show k=0 by omega,mul_zero] at this; omega
    have bound : k≤b/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
      apply Nat.le_of_mul_le_mul_left (c:=a) _ ap
      nlinarith only [congrArg (· *2) e,Nat.mul_le_mul_left b (show 2*i≤a by omega)]
    rw [ite_eq_left (show a∣b*i from ⟨k,e⟩),Finset.sum_boole]
    suffices (H (b/2)).filter (fun j => a*j=b*i)={k} by
      simp only [this,Finset.card_singleton,Nat.cast_one]
    ext j; simp [H,e,Nat.mul_right_inj ap.ne']; omega
  · rw [ite_eq_right h]; exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun e => h ⟨j,e.symm⟩)
private lemma reciprocity (a b : ℕ) (ha : Odd a) (hb : Odd b) :
    sum a b+sum b a=a/2*(b/2)+a.gcd b/2 := by
  change (∑ i ∈ H (a/2),b*i/a)+(∑ j ∈ H (b/2),a*j/b)=_
  rw [Finset.sum_congr rfl (fun i hi => row ha hb hi),
    Finset.sum_congr (s₁:=H (b/2)) rfl (fun j hj => row hb ha hj),
    Finset.sum_comm (s:=H (b/2)),←Finset.sum_add_distrib]
  simp_rw [←Finset.sum_add_distrib]
  have id (i j : ℕ) :
      (if a*j≤b*i then 1 else 0)+(if b*i≤a*j then 1 else 0)=1+(if a*j=b*i then 1 else 0) := by
    split_ifs <;> omega
  simp_rw [id,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Nat.card_Icc,H,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
  change a/2*(b/2)+(∑ i ∈ H (a/2),∑ j ∈ H (b/2),if a*j=b*i then (1:ℕ) else 0)=_
  rw [Finset.sum_congr rfl (fun i hi => tieRow ha hb hi),Finset.sum_boole,
    count a b 2 (posOdd ha) (posOdd hb) (by decide)]; rfl
private def folded (a i : ℕ) := if 2*i≤a/2 then 2*i else a-2*i
private lemma reindex {a : ℕ} (ha : Odd a) (f : ℕ → ℕ) :
    (∑ i ∈ H (a/2),f (folded a i))=∑ i ∈ H (a/2),f i := by
  have A := half ha
  apply Finset.sum_bij (fun i _ => folded a i)
  · intro i hi; obtain ⟨l,u⟩ := Finset.mem_Icc.mp hi
    apply Finset.mem_Icc.mpr; unfold folded; split <;> omega
  · intro i hi j hj eq; obtain ⟨l,u⟩ := Finset.mem_Icc.mp hi
    obtain ⟨v,w⟩ := Finset.mem_Icc.mp hj
    unfold folded at eq; split_ifs at eq <;> omega
  · intro j hj; obtain ⟨l,u⟩ := Finset.mem_Icc.mp hj; by_cases h : j%2=0
    · refine ⟨j/2,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      simp [folded,show 2*(j/2)≤a/2 by omega]; omega
    · refine ⟨(a-j)/2,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      simp [folded,show ¬2*((a-j)/2)≤a/2 by omega]; omega
  · intros; rfl
private lemma complement {a b i : ℕ} (ha : Odd a) (hb : Odd b) (hi : i ∈ H (a / 2)) :
    ((2*b*i/a:ℕ):ZMod 2)=((b*folded a i/a:ℕ):ZMod 2)+(if a/4 < i ∧ a ∣ b*i then 1 else 0) := by
  obtain ⟨l,u⟩ := Finset.mem_Icc.mp hi; have ap := posOdd ha; have bp := posOdd hb
  by_cases c : 2*i≤a/2
  · have h : ¬(a/4 < i ∧ a∣b*i) := by omega
    rw [folded,ite_eq_left c,ite_eq_right h,add_zero,show b*(2*i)=2*b*i by ring]
  rw [folded,ite_eq_right c]
  have s : 2*i≤a := by omega
  have e : b*(a-2*i)+2*b*i=a*b := by
    rw [Nat.mul_sub,show 2*b*i=b*(2*i) by ring,
      Nat.sub_add_cancel (Nat.mul_le_mul_left b s),mul_comm]
  let X := 2*b*i; let Y := b*(a-2*i)
  have id : X+Y=a*b := by dsimp [X,Y]; omega
  have hX := Nat.div_add_mod X a; have hY := Nat.div_add_mod Y a
  have lx := Nat.mod_lt X ap; have ly := Nat.mod_lt Y ap
  have remn : X%a+Y%a=0 ∨ X%a+Y%a=a := by
    have m : (X%a+Y%a)%a=0 := by rw [←Nat.add_mod,id]; simp
    obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero m
    have jlt : j<2 := by
      by_contra! h; have bd := Nat.mul_le_mul_left a h; omega
    interval_cases j <;> simp_all
  have oddA : a.Coprime 2 := (Nat.coprime_two_left.mpr ha).symm
  have divides : X%a=0 ↔ a∣b*i := by
    rw [←Nat.dvd_iff_mod_eq_zero]; dsimp [X]; rw [mul_assoc]; exact oddA.dvd_mul_left
  have quotient (t : ℕ) (he : X%a+Y%a=t*a) : X/a+Y/a+t=b := by
    apply Nat.eq_of_mul_eq_mul_left ap; nlinarith only [hX,hY,he,id]
  have qb : (b:ZMod 2)=1 := by
    obtain ⟨m,rfl⟩ := hb; push_cast; rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  change (↑(X/a):ZMod 2)=↑(Y/a)+_
  by_cases h : a∣b*i
  · rw [ite_eq_left (show a/4 < i ∧ a∣b*i from ⟨by omega,h⟩)]
    have z := divides.mpr h
    have he := quotient 0 (by omega); rw [add_zero] at he
    have H := congrArg (Nat.cast (R:=ZMod 2)) he; push_cast at H; rw [qb] at H
    exact (by decide : ∀ x y : ZMod 2,x+y=1 → x=y+1) _ _ H
  · rw [ite_eq_right (show ¬(a/4 < i ∧ a∣b*i) from fun e => h e.2),add_zero]
    have nz : X%a≠0 := fun e => h (divides.mp e)
    have he := quotient 1 (by omega)
    have H := congrArg (Nat.cast (R:=ZMod 2)) he; push_cast at H; rw [qb] at H
    exact (by decide : ∀ x y : ZMod 2,x+y+1=1 → x=y) _ _ H

private lemma correction (a b : ℕ) (oa : Odd a) (ob : Odd b) :
    (twice a b:ZMod 2)=((sum a b + (a.gcd b/2-a.gcd b/4):ℕ):ZMod 2) := by
  let A := H (a/2); let B := H (a/4)
  let T := A.filter fun i => a∣b*i; let S := B.filter fun i => a∣b*i
  have sub : S⊆T := by
    intro i h; obtain ⟨hi,d⟩ := Finset.mem_filter.mp h; obtain ⟨l,u⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨l,by omega⟩,d⟩
  have E : A.filter (fun i => a/4 < i ∧ a∣b*i)=T\S := by
    ext i; simp only [A,B,T,S,H,Finset.mem_filter,Finset.mem_Icc,Finset.mem_sdiff]
    by_cases h : a∣b*i <;> simp [h]; omega
  have Hc : (A.filter (fun i => a/4 < i ∧ a∣b*i)).card=a.gcd b/2-a.gcd b/4 := by
    rw [E,Finset.card_sdiff_of_subset sub]; exact congrArg₂ Nat.sub
      (count a b 2 (posOdd oa) (posOdd ob) (by decide))
      (count a b 4 (posOdd oa) (posOdd ob) (by decide))
  have ch (i : ℕ) (hi : i ∈ A) := complement oa ob hi
  change ((∑ i ∈ A,2*b*i/a:ℕ):ZMod 2)=_
  rw [Nat.cast_sum,Finset.sum_congr rfl ch,Finset.sum_add_distrib,Finset.sum_boole,Hc,←Nat.cast_sum]
  have eq := reindex oa (fun i => b*i/a); change (∑ i ∈ A,b*folded a i/a)=sum a b at eq
  rw [eq,Nat.cast_add]

end HalfSystemTies

open HalfSystemTies in
/-- **Hermite reciprocity for odd half-systems with a common divisor.**
For positive odd a and b sum the integer parts of bi/a over i=1 through (a−1)/2, and make a
second sum over the same indices with numerator 2bi. Write g for the greatest common divisor.
Adding the first sum to the first sum with a and b exchanged gives (a−1)(b−1)/4+(g−1)/2.
The parity of the second sum differs from the first by (g−1)/2 minus the integer part of g/4.
For 15 and 21 the first sums are 36 and 35 and the doubled sums are 75 and 74. At the primes
11 and 19 the first sums 23 and 22 give opposite quadratic reciprocity signs.

Source: Franz Lemmermeyer, *Hermite’s Identity and the Quadratic Reciprocity Law*, [Lemmas 1–3, pp. 1–2](https://arxiv.org/pdf/2206.01170#page=1).
The paper treats distinct odd primes. Here the two corrections count ties for odd inputs. -/
public theorem hermite_reciprocity_for_odd_half_systems_with_a_common_divisor :
    (∀ a b : ℕ, Odd a → Odd b →
      let g := a.gcd b
      sum a b+sum b a=((a-1)/2)*((b-1)/2)+(g-1)/2 ∧
      twice a b ≡ sum a b+((g-1)/2-g/4) [MOD 2]) ∧
    sum 15 21=36 ∧ sum 21 15=35 ∧ twice 15 21=75 ∧ twice 21 15=74 ∧
    sum 11 19=23 ∧ sum 19 11=22 ∧
    (letI primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩; legendreSym 11 19=(-1:ℤ)^(sum 11 19)) ∧
    (letI primeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩;
      legendreSym 19 11=(-1:ℤ)^(sum 19 11)) := by
  refine ⟨?_,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩
  intro a b oa ob; have ga : Odd (Nat.gcd a b) := by
    have H := Nat.gcd_dvd_left a b; by_contra! ne; have := ne.two_dvd.trans H
    exact (Nat.not_even_iff_odd.mpr oa) (even_iff_two_dvd.mpr this)
  have h (n : ℕ) (o : Odd n) : (n-1)/2=n/2 := by obtain ⟨k,rfl⟩ := o; omega
  dsimp only; rw [h _ oa,h _ ob,h _ ga]
  exact ⟨reciprocity a b oa ob,(ZMod.natCast_eq_natCast_iff ..).mp (correction a b oa ob)⟩

end MetaMathlibExt
