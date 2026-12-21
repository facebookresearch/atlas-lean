/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# When another independent trial cannot improve a binary decision

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7,
Nos. 1–3 (2011), 1–336, §2.2.3, pp. 22–23. Vadhan describes using repeated trials for error
reduction. The exact absence of gain at certain horizons for unequal bit laws is established here.
-/

@[expose] public section
namespace MathlibExt.Probability.BinomialTestSilentReplication
open Real

/-- **Optimal remaining error mass of a binary likelihood test.**
Let the current log odds be the integer $z$. A success raises them by $a$ and a
failure lowers them by $b$. The success probability under the reference hypothesis is
$q$; the other hypothesis weights a success by the additional factor $e^a$ and a
failure by $e^{-b}$. When those two new masses sum to one, this recursion gives the
optimal error mass in reference-law units: at a leaf, choose the heavier hypothesis.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §2.2.3, pp. 22–23. Vadhan studies amplification by independent
trials. This likelihood recursion allows the two outcomes to contribute different amounts of
evidence. -/
noncomputable def error (a b : ℕ) (q : ℝ) : ℕ → ℤ → ℝ
  | 0, z => min 1 (exp (z : ℝ))
  | n+1, z => q * error a b q n (z+a) + (1-q) * error a b q n (z-b)

private theorem leaf (a b : ℕ) (q : ℝ) (pq : 0 < q) (uq : q < 1)
    (law : q * exp (a : ℝ) + (1 - q) * exp (-(b : ℝ)) = 1) (z : ℤ) :
    error a b q 1 z ≤ error a b q 0 z ∧
      (error a b q 1 z = error a b q 0 z ↔ z+a≤0 ∨ 0≤z-b) := by
  let U := exp ((z:ℝ)+a); let V := exp ((z:ℝ)-b); let Z := exp (z:ℝ)
  have balance : q*U+(1-q)*V=Z := by
    dsimp [U,V,Z]
    rw [show (z:ℝ)-b=(z:ℝ)+(-(b:ℝ)) by ring,exp_add,exp_add]
    linear_combination exp (z:ℝ)*law
  have ordered : V≤U := by
    apply exp_le_exp.mpr
    linarith only [Nat.cast_nonneg a (α:=ℝ),Nat.cast_nonneg b (α:=ℝ)]
  have val : error a b q 1 z = q*min 1 U+(1-q)*min 1 V := by simp [error,U,V]
  have val0 : error a b q 0 z=min 1 Z := rfl
  have p := sub_pos.mpr uq
  have a1 : U≤1 ↔ z+a≤0 := by dsimp [U]; rw [exp_le_one_iff]; exact_mod_cast Iff.rfl
  have b1 : 1≤V ↔ 0≤z-b := by dsimp [V]; rw [one_le_exp_iff]; exact_mod_cast Iff.rfl
  rw [val,val0,←a1,←b1]; by_cases h : U≤1
  · have zz : Z≤1 := by nlinarith only [balance,mul_le_mul_of_nonneg_left h pq.le,
        mul_le_mul_of_nonneg_left (ordered.trans h) p.le]
    simp [min_eq_right (ordered.trans h),min_eq_right zz,balance,h]
  · by_cases l : 1≤V
    · have zz : 1≤Z := by nlinarith only [balance,mul_le_mul_of_nonneg_left l p.le,
          mul_le_mul_of_nonneg_left (l.trans ordered) pq.le]
      simp [min_eq_left (l.trans ordered),min_eq_left zz,l]
    · rw [min_eq_left (le_of_not_ge h),min_eq_right (le_of_not_ge l)]
      have lt : q*1+(1-q)*V < min 1 Z := lt_min
        (by nlinarith only [mul_pos p (sub_pos.mpr (lt_of_not_ge l))])
        (by nlinarith only [balance,mul_pos pq (sub_pos.mpr (lt_of_not_ge h))])
      exact ⟨lt.le,⟨fun e ↦ (lt.ne e).elim,fun H ↦ H.elim (fun u ↦ (h u).elim) (fun u ↦ (l
          u).elim)⟩⟩

private theorem paths (a b : ℕ) (q : ℝ) (pq : 0 < q) (uq : q < 1)
    (law : q * exp (a : ℝ) + (1 - q) * exp (-(b : ℝ)) = 1) (n : ℕ) (z : ℤ) :
    let safe := fun k : ℕ ↦ let y := z+(k:ℤ)*(a+b)-(n:ℤ)*b; y+a≤0 ∨ 0≤y-b
    error a b q (n+1) z ≤ error a b q n z ∧
      (error a b q (n+1) z = error a b q n z ↔ ∀ k≤n,safe k) := by
  induction n generalizing z with
  | zero => simpa using leaf a b q pq uq law z
  | succ n ih =>
    intro safe
    obtain ⟨lu,eu⟩ := ih (z+a); obtain ⟨lv,ev⟩ := ih (z-b)
    have step := add_le_add (mul_le_mul_of_nonneg_left lu pq.le)
      (mul_le_mul_of_nonneg_left lv (sub_nonneg.mpr uq.le))
    refine ⟨step,?_⟩
    let safe' := fun (s : ℤ) (k : ℕ) ↦ let y := s+(k:ℤ)*(a+b)-(n:ℤ)*b; y+a≤0 ∨ 0≤y-b
    have up k : safe (k+1) ↔ safe' (z+a) k := by dsimp [safe,safe']; ring_nf
    have dn k : safe k ↔ safe' (z-b) k := by dsimp [safe,safe']; ring_nf
    constructor
    · intro E; change q*_+(1-q)*_=q*_+(1-q)*_ at E
      have U : error a b q (n+1) (z+a)=error a b q n (z+a) := by
        apply le_antisymm lu; by_contra! lt
        nlinarith only [E,mul_lt_mul_of_pos_left lt pq,mul_le_mul_of_nonneg_left lv
            (sub_nonneg.mpr uq.le)]
      have V : error a b q (n+1) (z-b)=error a b q n (z-b) := by
        apply le_antisymm lv; by_contra! lt
        nlinarith only [E,mul_lt_mul_of_pos_left lt (sub_pos.mpr uq),mul_le_mul_of_nonneg_left
            lu pq.le]
      intro k hk; cases k with
      | zero => exact (dn 0).mpr (ev.mp V 0 (by omega))
      | succ k => exact (up k).mpr (eu.mp U k (by omega))
    · intro H; have U := eu.mpr (fun k hk ↦ (up k).mp (H (k+1) (by omega)))
      have V := ev.mpr (fun k hk ↦ (dn k).mp (H k (by omega)))
      change q*_+(1-q)*_=q*_+(1-q)*_; rw [U,V]

/-- **An extra trial is silent exactly at the divisibility times of its asymmetric evidence.**
Take unequal positive integer evidence sizes $a,b$ for the two outcomes and equal
prior weights. Choose the reference success probability so that multiplying its two
outcome probabilities by $e^a,e^{-b}$ gives another probability law. After $n$
trials, one more leaves optimal error unchanged exactly if $a+b$ divides $(n+1)b$;
at every other horizon the optimal error is strictly smaller. Neither hypothesis is
deterministic, and the result uses no majority rule.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §2.2.3, pp. 22–23. Vadhan motivates replication as error
reduction. The silent horizons below concern the exact Bayes test of these asymmetric simple
hypotheses. -/
theorem silent (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) (asym : a ≠ b) :
    let U := exp (a:ℝ); let V := exp (-(b:ℝ)); let q := (1-V)/(U-V)
    0<q ∧ q<1 ∧ q*U+(1-q)*V=1 ∧
      (error a b q (n+1) 0 = error a b q n 0 ↔ a+b ∣ (n+1)*b) ∧
      (error a b q (n+1) 0 < error a b q n 0 ↔ ¬a+b ∣ (n+1)*b) ∧
      (error a b q 2 0 < error a b q 1 0) := by
  intro U V q
  have A : 1<U := one_lt_exp_iff.mpr (by exact_mod_cast ha)
  have B : V<1 := exp_lt_one_iff.mpr (by exact_mod_cast (show -(b:ℤ)<0 by omega))
  have pd := sub_pos.mpr (B.trans A)
  have pq : 0<q := div_pos (sub_pos.mpr B) pd
  have uq : q<1 := (div_lt_one pd).mpr (by linarith)
  have law : q*U+(1-q)*V=1 := by dsimp [q]; field_simp [pd.ne']; ring
  have classify (m : ℕ) : error a b q (m+1) 0 = error a b q m 0 ↔ a+b ∣ (m+1)*b := by
    rw [(paths a b q pq uq law m 0).2]; let d := a+b; let v := (m+1)*b
    have positive : 0<d := by dsimp [d]; omega
    have small : v<(m+1)*d := by dsimp [d,v]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have no (k : ℕ) : (let y := (0:ℤ)+(k:ℤ)*(a+b)-(m:ℤ)*b; y+a≤0 ∨ 0≤y-b) ↔
        (k+1)*d≤v ∨ v≤k*d := by
      dsimp [v,d]; zify
      constructor <;> rintro (h|h)
      · left; linarith only [h]
      · right; linarith only [h]
      · left; linarith only [h]
      · right; linarith only [h]
    constructor
    · intro H
      let k := v/d
      have hk : k≤m := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul positive).mpr small)
      have low := Nat.div_mul_le_self v d; have upper := Nat.lt_mul_div_succ v positive
      rcases (no k).mp (H k hk) with h|h
      · rw [Nat.mul_comm] at h; exfalso; exact (Nat.not_le_of_lt upper) h
      · exact ⟨k, (Nat.le_antisymm h low).trans (Nat.mul_comm k d)⟩
    · rintro ⟨j,hj⟩ k _; apply (no k).mpr; change v=d*j at hj; rw [hj]
      rcases lt_or_ge k j with h|h
      · left; rw [Nat.mul_comm d]; exact Nat.mul_le_mul_right _ (by omega)
      · right; rw [Nat.mul_comm d]; exact Nat.mul_le_mul_right _ h
  have monot m := (paths a b q pq uq law m 0).1
  refine ⟨pq,uq,law,classify n,lt_iff_le_and_ne.trans (by simp [monot n,classify n]),?_⟩
  apply lt_of_le_of_ne (monot 1); intro eq
  obtain ⟨j,hj⟩ := (classify 1).mp eq
  have l : 0<j := by
    by_contra! h; have z : j=0 := by omega
    rw [z,mul_zero] at hj; omega
  have u : j<2 := by by_contra! h; have v := Nat.mul_le_mul_left (a+b) h; nlinarith only [v,hj,ha]
  have : j=1 := by omega
  rw [this,mul_one] at hj; omega

end MathlibExt.Probability.BinomialTestSilentReplication
