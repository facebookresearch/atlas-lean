/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-! # The integral roots of Strassmann's quintic at every prime -/

namespace MetaMathlibExt
open PadicInt Polynomial
local instance quinticFiveIsPrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev f {R : Type*} [CommRing R] (p : ℕ) (x : R) := 1+p*x+x^2+p*x^5
private lemma small {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : ‖x‖<1 ↔ toZMod x=0 := by
  rw [norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,← ker_toZMod]; rfl
private lemma red {p n r : ℕ} [Fact p.Prime] (N : 0 < n) (x : ℤ_[p]) (h : toZModPow n x = r) :
    toZMod x=r := by
  apply sub_eq_zero.mp; rw [← map_natCast toZMod,← map_sub,← RingHom.mem_ker,ker_toZMod,
    maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
  apply dvd_trans (dvd_pow_self (p:ℤ_[p]) N.ne')
  rw [← Ideal.mem_span_singleton,← ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast,h,sub_self]
private lemma res {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : toZMod (f p x)=1+(toZMod x)^2 := by
  simp [f]
private lemma lift {p : ℕ} [Fact p.Prime] (odd : p ≠ 2) (r : ZMod p) (h : r ^ 2 = -1) :
    ∃! z : ℤ_[p], f p z=0 ∧ toZMod z=r := by
  let F : ℤ_[p][X] := 1+C (p:ℤ_[p])*X+X^2+C (p:ℤ_[p])*X^5
  let a : ℤ_[p] := r.val
  have A : toZMod a=r := by simp [a]
  have eval (x : ℤ_[p]) : F.aeval x=f p x := by simp [f,F]
  have D : toZMod (F.derivative.aeval a)=2*r := by simp [F,map_ofNat,A]; norm_num
  have hn : ‖F.derivative.aeval a‖=1 := by
    apply le_antisymm (norm_le_one _); apply le_of_not_gt; intro L
    rw [small,D,mul_eq_zero] at L
    rcases L with t|t
    · have E := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using t)
      exact odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp E)
    · rw [t,zero_pow (by decide)] at h; exact (by simp : (-1:ZMod p)≠0) h.symm
  obtain ⟨z,Z,S,_,U⟩ := hensels_lemma (F:=F) (a:=a) (by
    rw [hn,one_pow,eval,small,res,A,h,add_neg_cancel])
  rw [eval] at Z; rw [hn,small,map_sub,A,sub_eq_zero] at S
  refine ⟨z,⟨Z,S⟩,?_⟩; rintro y ⟨Y,E⟩
  exact U y (by rwa [eval]) (by rw [hn,small,map_sub,A,E,sub_self])
private noncomputable def eqv {p : ℕ} [Fact p.Prime] (odd : p ≠ 2) :
    {x : ℤ_[p] // f p x=0} ≃ {r : ZMod p // r^2 = -1} := by
  let F (x : {x : ℤ_[p] // f p x=0}) : {r : ZMod p // r^2 = -1} :=
    ⟨toZMod x.val,by
      have h := congrArg toZMod x.property; rw [res,map_zero] at h; linear_combination h⟩
  apply Equiv.ofBijective F; constructor
  · intro x y E; apply Subtype.ext
    apply (lift odd (toZMod x.val) (F x).property).unique ⟨x.property,rfl⟩
    exact ⟨y.property,(congrArg Subtype.val E).symm⟩
  · rintro ⟨r,R⟩; obtain ⟨x,X,E⟩ := (lift odd r R).exists
    exact ⟨⟨x,X⟩,Subtype.ext E⟩
private lemma cnt {p : ℕ} [Fact p.Prime] (odd : p ≠ 2) :
    Nat.card {r : ZMod p // r^2 = -1}=if p%4=1 then 2 else 0 := by
  have o := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two odd)
  by_cases h : p%4=1
  · rw [ite_eq_left h]; obtain ⟨r,R⟩ := (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p%4≠3))
    have r2 : r^2=(-1:ZMod p) := by simpa [pow_two] using R.symm
    have nz : r≠-r := by
      intro N; have E : (2:ZMod p)*r=0 := by linear_combination N
      rcases mul_eq_zero.mp E with H|H
      · exact odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using H)))
      · rw [H,zero_pow (by decide)] at r2; exact (by simp : (-1:ZMod p)≠0) r2.symm
    let g (b : Bool) : {s : ZMod p // s^2 = -1} := if b then ⟨r,r2⟩ else ⟨-r,by simpa using r2⟩
    have G : Function.Bijective g := by
      constructor
      · intro x y E; cases x <;> cases y <;> simp_all [g,eq_comm]
      · rintro ⟨s,S⟩; rcases sq_eq_sq_iff_eq_or_eq_neg.mp (S.trans r2.symm) with H|H
        · exact ⟨true,Subtype.ext H.symm⟩
        · exact ⟨false,Subtype.ext H.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective g G),Nat.card_eq_fintype_card]; decide
  · rw [ite_eq_right h]
    have N : ¬IsSquare (-1:ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    let _ : IsEmpty {r : ZMod p // r^2 = -1} :=
      ⟨fun x ↦ N ⟨x.val,by simpa [pow_two] using x.property.symm⟩⟩
    simp

/-- **The integral roots of Strassmann's quintic are classified by the prime modulo four.**
For a prime $p$ let $f_p=1+pX+X^2+pX^5$, a polynomial over the $p$-adic integers $\mathbb Z_p$.
Its coefficient of degree two has $p$-adic norm $1$, and every coefficient of higher degree has
$p$-adic norm less than $1$. The number of distinct roots of $f_p$ in $\mathbb Z_p$ is $2$ when
$p\equiv 1 \pmod 4$ and $0$ otherwise. For odd $p$, each solution $r$ of $r^2=-1$ modulo $p$ lifts
to exactly one root of $f_p$ in $\mathbb Z_p$ that reduces to $r$ modulo $p$. Every root of $f_5$ in
$\mathbb Z_5$ is congruent either to $2$ modulo $5$ and to $52$ modulo $625$, or to $3$ modulo $5$
and to $563$ modulo $625$.

Source: K. Conrad, [*Strassmann’s theorem and an application*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/strassmannapplication.pdf),
Example 4.2, p. 6. The counts at 2, 3 and 5 are given there. The general classification
and the residues modulo 625 are derived here. -/
public theorem integral_roots_of_the_strassmann_quintic_at_every_prime (p : ℕ) [Fact p.Prime] :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let F (x : ℤ_[p]) := 1+p*x+x^2+p*x^5
    let P : ℤ_[p][X] := 1+C (p:ℤ_[p])*X+X^2+C (p:ℤ_[p])*X^5
    (‖P.coeff 2‖=1 ∧ ∀ n>2, ‖P.coeff n‖<1) ∧
    Nat.card {x : ℤ_[p] // F x=0}=(if p%4=1 then 2 else 0) ∧
    (p≠2 → ∀ r : ZMod p, r^2 = -1 → ∃! x : ℤ_[p], F x=0 ∧ toZMod x=r) ∧
    (∀ x : ℤ_[5], (1:ℤ_[5])+5*x+x^2+5*x^5=0 →
       (toZMod x=2 ∧ toZModPow 4 x=52) ∨ (toZMod x=3 ∧ toZModPow 4 x=563)) := by
  refine ⟨⟨?_,?_⟩,?_,fun odd r h ↦ lift odd r h,?_⟩
  · simp [coeff_X_pow,coeff_one]
  · intro n h; simp only [coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_one]
    have P : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have Q : (p:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ P
    split_ifs <;> simp_all
  · by_cases P : p=2
    · subst p; let _ : IsEmpty {x : ℤ_[2] // f 2 x=0} := ⟨fun x ↦ by
        have H := congrArg (toZModPow 2) x.property
        simp only [f,map_add,map_mul,map_pow,map_one,map_zero,map_natCast] at H
        exact (by decide : ∀ u : ZMod 4, f 2 u≠0) _ H⟩
      change Nat.card {x : ℤ_[2] // f 2 x=0}=_; simp
    · exact (Nat.card_congr (eqv P)).trans (cnt P)
  · intro x h; have Z := congrArg (toZModPow 4) h
    simp only [map_add,map_one,map_mul,map_ofNat,map_pow,map_zero] at Z
    have L := (by decide +kernel : ∀ u : ZMod 625, f 5 u=0 → u=52 ∨ u=563) _ Z
    rcases L with l|l
    · exact Or.inl ⟨(red (n:=4) (by decide) x l).trans (by decide),l⟩
    · exact Or.inr ⟨(red (n:=4) (by decide) x l).trans (by decide),l⟩

end MetaMathlibExt
