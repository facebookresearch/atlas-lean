/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Exact ticket cost of a tangentially calibrated observation clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies walks sampled over successive steps. The integral
calibration price for random clock schedules is local.
-/

@[expose] public section

namespace MathlibExt.Probability.ClockContactTicketPrice
open Polynomial Finset

private noncomputable abbrev lift (p : ℕ[X]) := p.map (Nat.castRingHom ℚ)

private theorem eval_bound (p : ℕ[X]) : |(lift p).eval (-1)| ≤ ((p.eval (1:ℕ) : ℕ) : ℚ) := by
  let m := p.natDegree+1
  have hi : (lift p).natDegree<m := natDegree_map_le.trans_lt (Nat.lt_succ_self _)
  rw [eval_eq_sum_range' hi,eval_eq_sum_range' (show p.natDegree<m from Nat.lt_succ_self _)]
  push_cast; apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro i _; simp [lift,coeff_map,abs_mul,abs_pow]

private noncomputable def banks : List ℕ → ℕ[X] × ℕ[X]
  | [] => (1,0)
  | a::t => let p := banks t; (p.1+C a*X*p.2,p.2+C a*X*p.1)

private theorem facts (t : List ℕ) :
    (banks t).1.natDegree≤t.length ∧ (banks t).2.natDegree≤t.length ∧
    ((banks t).1.eval 1+(banks t).2.eval 1)=(t.map (fun a ↦ 1+a)).prod ∧
    lift (banks t).1-lift (banks t).2=(t.map (fun a : ℕ ↦ 1-C (a:ℚ)*X)).prod := by
  induction t with
  | nil => simp [banks,lift]
  | cons a t ih =>
    obtain ⟨d,e,s,h⟩ := ih
    have deg (p : ℕ[X]) : (C a*X*p).natDegree≤1+p.natDegree :=
      natDegree_mul_le.trans (Nat.add_le_add_right ((natDegree_C_mul_le ..).trans (le_of_eq
          natDegree_X)) _)
    simp only [banks,List.length_cons,List.map_cons,List.prod_cons]
    refine ⟨(natDegree_add_le ..).trans (max_le (by omega) ((deg _).trans (by omega))),
      (natDegree_add_le ..).trans (max_le (by omega) ((deg _).trans (by omega))),?_,?_⟩
    · simp only [eval_add,eval_mul,eval_C,eval_X,mul_one]; rw [←s]; ring
    · simp only [lift,Polynomial.map_add,Polynomial.map_mul,map_C,map_X] at *
      rw [←h,show (Nat.castRingHom ℚ) a=(a:ℚ) from rfl]; ring

private theorem twice {f : ℚ[X]} {r : ℚ} (a : f.eval r = 0) (b : f.derivative.eval r = 0) :
    (X-C r)^2 ∣ f := by
  obtain ⟨p,e⟩ := dvd_iff_isRoot.mpr a
  rw [e,derivative_mul] at b; have h : p.eval r=0 := by simpa using b
  obtain ⟨q,z⟩ := dvd_iff_isRoot.mpr h; exact ⟨q,by rw [e,z]; ring⟩

/-- **A reciprocal discount contact has an exact seed price at the tight clock deadline.**
An integer polynomial with nonnegative coefficients assigns that many tickets to each
stopping age, starting at zero. Give two distinct clocks equally many tickets and a
deadline of $k+3$. Their unnormalized responses agree to order at least $k+1$ at one
(the first $k$ factorial moments and total mass match), and in both value and slope at
$1/b$, where $b≥2$ is an integer. Such a pair exists with at most $N$ tickets per clock
exactly when $2^k(b+1)^2≤N$. No coprimality or symmetry of the clock laws is assumed.
The scale of the ticket counts matters; the assertion is not just the number of roots
of a real polynomial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan uses walks observed over multiple steps. The exact ticket
requirement for two calibrated random observation clocks is local. -/
theorem price (b k N : ℕ) (hb : 2 ≤ b) :
    let r : ℚ := 1/b
    (∃ p q : ℕ[X],p.natDegree≤k+3 ∧ q.natDegree≤k+3 ∧ p.eval 1=q.eval 1 ∧ p.eval 1≤N ∧
      let D := p.map (Nat.castRingHom ℚ)-q.map (Nat.castRingHom ℚ)
      D≠0 ∧ (X-1)^(k+1)∣D ∧ D.eval r=0 ∧ D.derivative.eval r=0) ↔ 2^k*(b+1)^2≤N := by
  intro r
  have br : (2:ℚ)≤b := by exact_mod_cast hb
  have bn : (b:ℚ)≠0 := by linarith
  have rb : r*(b:ℚ)=1 := div_mul_cancel₀ _ bn
  have rn : r≠1 := by intro z; rw [z,one_mul] at rb; linarith
  constructor
  · rintro ⟨p,q,hp,hq,eq,cap,dn,atOne,z,dz⟩; let D := lift p-lift q
    have cop : IsCoprime (X-(1:ℚ[X])) (X-C r) := by
      have h := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr rn.symm)
      simpa using isCoprime_X_sub_C_of_isUnit_sub h
    obtain ⟨W,hw⟩ := cop.pow.mul_dvd atOne (twice z dz); change D=_ at hw
    have wn : W≠0 := by intro v; exact dn (by simpa [v] using hw)
    have bd : D.natDegree≤k+3 := (natDegree_sub_le ..).trans (max_le (natDegree_map_le.trans
        hp) (natDegree_map_le.trans hq))
    have nz : (X-(1:ℚ[X]))≠0 := by simpa using (X_sub_C_ne_zero (1:ℚ))
    have dr : (X-(1:ℚ[X])).natDegree=1 := by simpa using (natDegree_X_sub_C (1:ℚ))
    have w0 : W.natDegree=0 := by
      rw [hw,natDegree_mul (mul_ne_zero (pow_ne_zero _ nz) (pow_ne_zero _ (X_sub_C_ne_zero r))) wn,
        natDegree_mul (pow_ne_zero _ nz) (pow_ne_zero _ (X_sub_C_ne_zero
            r)),natDegree_pow,natDegree_pow,dr,natDegree_X_sub_C] at bd
      omega
    rw [eq_C_of_natDegree_eq_zero w0] at hw
    have val (x : ℚ) : D.eval x=(x-1)^(k+1)*(x-r)^2*W.coeff 0 := by rw [hw]; simp
    have rr : r≠0 := by intro h; rw [h,zero_mul] at rb; norm_num at rb
    have lead : D.eval 0≠0 := by
      rw [val]
      have non : W.coeff 0 ≠ 0 := by
        intro v; exact wn (by rw [eq_C_of_natDegree_eq_zero w0,v,C_0])
      simp [rr,non]
    have id : D.eval (-1)=2^(k+1)*((b:ℚ)+1)^2*D.eval 0 := by
      rw [val,val,show (-1:ℚ)-1=2*(0-1) by norm_num,mul_pow,
        show (-1:ℚ)-r=((b:ℚ)+1)*(0-r) by linarith only [rb]]; ring
    have val0 : D.eval 0=(p.coeff 0:ℚ)-(q.coeff 0:ℚ) := by
      simp [D,lift,←coeff_zero_eq_eval_zero]
    have abs0 : 1≤|D.eval 0| := by
      rw [val0] at lead ⊢; rcases lt_trichotomy (p.coeff 0) (q.coeff 0) with lt|same|lt
      · rw [abs_of_nonpos (by exact_mod_cast (show (p.coeff 0:ℤ)-(q.coeff 0:ℤ)≤0 by omega))]
        exact_mod_cast (show (1:ℤ)≤ -((p.coeff 0:ℤ)-q.coeff 0) by omega)
      · simp [same] at lead
      · rw [abs_of_nonneg (by exact_mod_cast (show 0≤(p.coeff 0:ℤ)-(q.coeff 0:ℤ) by omega))]
        exact_mod_cast (show (1:ℤ)≤(p.coeff 0:ℤ)-q.coeff 0 by omega)
    have up : |D.eval (-1)|≤2*(N:ℚ) := by
      dsimp [D]; rw [eval_sub]; apply (abs_sub ..).trans
      have a := eval_bound p
      have b := eval_bound q
      rw [←eq] at b
      have h : ((p.eval (1:ℕ) : ℕ) : ℚ)≤N := by
        exact_mod_cast cap
      linarith
    rw [id,abs_mul,abs_of_nonneg (by positivity)] at up
    have mul := mul_le_mul_of_nonneg_left abs0 (show (0:ℚ)≤2^(k+1)*((b:ℚ)+1)^2 by positivity)
    exact_mod_cast (show (2:ℚ)^k*((b:ℚ)+1)^2≤N by
      rw [pow_succ] at mul up; nlinarith only [mul,up])
  · intro cap; let t := List.replicate (k+1) 1 ++ [b,b]; obtain ⟨dp,dq,mass,diff⟩ := facts t
    have e : lift (banks t).1-lift (banks t).2=(1-X)^(k+1)*(1-C (b:ℚ)*X)^2 := by
      simpa [t,pow_two,mul_assoc] using diff
    have D0 := congrArg (fun f : ℚ[X] ↦ f.eval 0) e
    have dn : lift (banks t).1-lift (banks t).2≠0 := by intro z; rw [z] at D0; norm_num at D0
    have d1 := congrArg (fun f : ℚ[X] ↦ f.eval 1) e
    have d1' : (((banks t).1.eval (1:ℕ) : ℕ) : ℚ) - ((banks t).2.eval (1:ℕ) : ℕ) = 0 := by
      simpa [lift,eval_map] using d1
    have same : (banks t).1.eval 1=(banks t).2.eval 1 := by exact_mod_cast (sub_eq_zero.mp d1')
    have size : (banks t).1.eval 1=2^k*(b+1)^2 := by
      rw [←same] at mass
      simp [t,pow_succ] at mass
      nlinarith only [mass]
    refine ⟨(banks t).1,(banks t).2,by simpa [t] using dp,by simpa [t] using dq,same,size ▸
        cap,dn,?_,?_,?_⟩
    · rw [e,show (1:ℚ[X])-X=(-1)*(X-1) by ring,mul_pow]
      exact ⟨(-1)^(k+1)*(1-C (b:ℚ)*X)^2,by ring⟩
    · rw [e]
      simp only [eval_mul,eval_pow,eval_sub,eval_one,eval_C,eval_X]
      rw [mul_comm (b:ℚ),rb]
      ring
    · rw [e,derivative_mul,derivative_sq]
      simp only [eval_add,eval_mul,eval_pow,eval_sub,eval_one,eval_C,eval_X]
      rw [mul_comm (b:ℚ) r,rb]
      ring

end MathlibExt.Probability.ClockContactTicketPrice
