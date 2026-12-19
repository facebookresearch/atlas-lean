/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! # Inverse totient fibers at twice a prime square -/

namespace MetaMathlibExt
private lemma gap {q : ℕ} (prime : q.Prime) (large : 3 < q) (m : ℕ) : m.totient≠2*q^2 := by
  have odd := prime.odd_of_ne_two (by omega); have noFour : ¬4∣2*q^2 := by
    intro h; have even : 2∣q^2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) h
    exact (odd.pow (n:=2)).not_two_dvd_nat even
  induction m using Nat.recOnPrimeCoprime with
  | zero => change 0≠2*q^2; exact (by positivity : 0<2*q^2).ne
  | prime_pow p n pp =>
    cases n with
    | zero => simp; nlinarith
    | succ n =>
      rw [Nat.totient_prime_pow pp (Nat.succ_pos n),show n.succ-1=n by omega]
      intro h; by_cases eq : p=2
      · subst p; have d : q∣2^n := by
          have h' : 2^n=2*q^2 := by simpa using h
          rw [h']; exact dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2≠0)) 2
        have := prime.dvd_of_dvd_pow d
        exact (by omega : q≠2) ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp this)
      · cases n with
        | zero =>
          have h' : p-1=2*q^2 := by simpa using h
          have e : p=2*q^2+1 := by have := pp.two_le; omega
          have nq : ¬3∣q := fun h ↦
            (by omega : 3≠q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp h)
          have r : q%3=1 ∨ q%3=2 := by omega
          have d : 3∣p := by
            apply Nat.dvd_of_mod_eq_zero; rw [e]; rcases r with r|r <;>
              simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod q 2 3,r]
          have p3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d; nlinarith
        | succ t =>
          have dp : p∣2*q^2 := h ▸ dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero t)) _
          rcases pp.dvd_mul.mp dp with d|d
          · exact eq ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
          have pq := (Nat.prime_dvd_prime_iff_eq pp prime).mp (pp.dvd_of_dvd_pow d); subst p
          have cop : (q-1).Coprime q :=
            ((Nat.coprime_self_sub_right (by omega : 1≤q)).mpr (Nat.coprime_one_right q)).symm
          have ds : q-1∣2*q^2 := h ▸ dvd_mul_left ..
          have two := (cop.pow_right 2).dvd_of_dvd_mul_left (mul_comm 2 (q^2) ▸ ds)
          have := Nat.le_of_dvd (by decide : 0<2) two; omega
  | coprime a b ha hb cop ia ib =>
    rw [Nat.totient_mul cop]; by_cases a2 : a=2
    · simpa [a2,Nat.totient_two] using ib
    · by_cases b2 : b=2
      · simpa [b2,Nat.totient_two] using ia
      · intro eq; have D := Nat.mul_dvd_mul ((Nat.totient_even (by omega : 2<a)).two_dvd)
            ((Nat.totient_even (by omega : 2<b)).two_dvd)
        exact noFour (eq ▸ D)
private lemma bound (m : ℕ) : m ≤ (if 2∣m then 2 else 1)*m.totient^2 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n pp =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.totient_prime_pow pp (Nat.succ_pos n),show n.succ-1=n by omega,pow_succ]
      by_cases eq : p=2
      · subst p; rw [ite_eq_left (by exact dvd_mul_left ..)]; simp
        have h : 1≤2^n := Nat.one_le_pow _ _ (by decide); nlinarith [Nat.mul_le_mul_left (2^n) h]
      · have odd := pp.odd_of_ne_two eq
        have N := (Nat.odd_mul.mpr ⟨odd.pow (n:=n),odd⟩).not_two_dvd_nat
        rw [ite_eq_right N,one_mul]; have P := pp.two_le; have big : 3≤p := by omega
        have pm : p-1+1=p := by omega
        have h : p≤(p-1)^2 := by
          nlinarith [Nat.zero_le ((p-1)-2),Nat.sub_add_cancel (by omega : 2≤p-1)]
        have u : 1≤p^n := Nat.one_le_pow _ _ pp.pos
        calc p^n*p ≤ p^n*(p-1)^2 := Nat.mul_le_mul_left _ h
             _ ≤ (p^n*(p-1))^2 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by nlinarith)
  | coprime a b ha hb cop ia ib =>
    rw [Nat.totient_mul cop,mul_pow]; have H := Nat.mul_le_mul ia ib
    have n : ¬(2∣a ∧ 2∣b) := fun ⟨A,B⟩ ↦ (by decide : 2≠1) (Nat.eq_one_of_dvd_coprimes cop A B)
    by_cases A : 2∣a <;> by_cases B : 2∣b
    · exact (n ⟨A,B⟩).elim
    all_goals simp only [Nat.prime_two.dvd_mul,A,B,or_true,true_or,or_self,ite_true,ite_false,
      one_mul] at H ⊢; nlinarith only [H]
private lemma fiber8 (m : ℕ) : m.totient=8 ↔ m∈({15,16,20,24,30}:Finset ℕ) := by
  by_cases h : m<129
  · exact (show ∀ i : Fin 129, i.val.totient=8 ↔ i.val∈({15,16,20,24,30}:Finset ℕ) by
      decide +kernel) ⟨m,h⟩
  · have b := bound m; simp only [Finset.mem_insert,Finset.mem_singleton]; constructor
    · intro E; rw [E] at b; split_ifs at b <;> omega
    · omega
private lemma fiber18 (m : ℕ) : m.totient=18 ↔ m∈({19,27,38,54}:Finset ℕ) := by
  by_cases h : m<649
  · exact (show ∀ i : Fin 649, i.val.totient=18 ↔ i.val∈({19,27,38,54}:Finset ℕ) by
      decide +kernel) ⟨m,h⟩
  · have b := bound m; simp only [Finset.mem_insert,Finset.mem_singleton]; constructor
    · intro E; rw [E] at b; split_ifs at b <;> omega
    · omega

/-- **Twice a prime square has an empty totient fiber except at two and three.**
At two there are five preimages; at three there are four. For all larger primes the
obstruction is arithmetic, not a finite search over possible preimages.

Source: K. Conrad, [*The Chinese remainder theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf),
Example 4.4, pp. 5–6. The complete exceptional fibers are derived here. -/
public theorem all_totient_fibers_at_twice_a_prime_square (q : ℕ) (prime : q.Prime) (m : ℕ) :
    m.totient=2*q^2 ↔ (q=2 ∧ m∈({15,16,20,24,30}:Finset ℕ)) ∨
      (q=3 ∧ m∈({19,27,38,54}:Finset ℕ)) := by
  by_cases a : q=2
  · subst q; simpa using fiber8 m
  by_cases b : q=3
  · subst q; simpa using fiber18 m
  have h := prime.two_le; simp [a,b,gap prime (by omega) m]

end MetaMathlibExt
