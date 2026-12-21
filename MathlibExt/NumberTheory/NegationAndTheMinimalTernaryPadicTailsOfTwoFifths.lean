/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.Digits
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Negation of p-adic digits and the two ternary tails of two fifths -/

namespace MetaMathlibExt
open PadicInt
open scoped Fin.NatCast

private lemma shift {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]} {d : ℕ} (hd : d < p) (h : a = d + p * b) :
    a.padicDigit 0=d ∧ ∀ n, a.padicDigit (n+1)=b.padicDigit n := by
  have aux (n : ℕ) : a.appr (n+1)=d+p*b.appr n := by
    have ht := b.appr_lt n
    have H : d+p*b.appr n < p^(n+1) := by
      have H := Nat.mul_le_mul_left p (show b.appr n + 1 ≤ p^n by omega)
      rw [pow_succ]; nlinarith only [hd,H]
    have HE := zmod_congr_of_sub_mem_span (n+1) a _ (d+p*b.appr n) (a.appr_spec _) (by
      rw [Ideal.mem_span_singleton]; obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (b.appr_spec n)
      refine ⟨c,?_⟩; rw [h,pow_succ]; push_cast; linear_combination (p:ℤ_[p])*hc)
    have HH := congrArg ZMod.val HE
    simpa only [ZMod.val_natCast_of_lt H,ZMod.val_natCast_of_lt (a.appr_lt _)] using HH
  constructor
  · simpa [PadicInt.padicDigit,PadicInt.appr] using aux 0
  · intro n; have ha := a.appr_succ_eq (n+1); have hb := b.appr_succ_eq n
    rw [aux,aux,hb,pow_succ] at ha
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos _ : 0 < p^n)
    apply Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos
    nlinarith only [ha]


private lemma stream (p den : ℕ) [Fact p.Prime] (hd : p.Coprime den) (num : ℕ → ℤ)
    (d : ℕ → ℕ) (bound : ∀ n, d n < p) (step : ∀ n, num n = den * (d n : ℤ) + p * num (n + 1)) :
    ∃ a : ℤ_[p], den * a = num 0 ∧ ∀ n, a.padicDigit n = d n := by
  obtain ⟨w,hw⟩ := isUnit_iff.mpr (norm_natCast_eq_one_iff.mpr hd)
  let u : ℤ_[p] := ↑w⁻¹
  have U : (den:ℤ_[p])*u=1 := hw ▸ w.mul_inv
  let a (i : ℕ) := (num i:ℤ_[p])*u
  have S (i : ℕ) : a i = d i + p * a (i+1) := by
    have H := congrArg (fun z : ℤ ↦ (z:ℤ_[p])) (step i); push_cast at H
    dsimp [a]; linear_combination u*H+(d i:ℤ_[p])*U
  have D (i n : ℕ) : (a i).padicDigit n=d (i+n) := by
    induction n generalizing i with
    | zero => simpa using (shift (bound i) (S i)).1
    | succ n ih => rw [(shift (bound i) (S i)).2,ih]; congr 1; omega
  refine ⟨a 0,?_,fun n ↦ by simpa using D 0 n⟩; dsimp [a]; linear_combination (num 0:ℤ_[p])*U

private lemma negAppr {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) (n : ℕ) :
    (-a).appr n+a.appr n=if a.appr n=0 then 0 else p^n := by
  have V (x : ℤ_[p]) : (toZModPow n x).val=x.appr n := ZMod.val_natCast_of_lt (appr_lt x n)
  by_cases h : a.appr n=0
  · have Z := (ZMod.val_eq_zero _).mp ((V a).trans h)
    rw [ite_eq_left h,← V (-a),map_neg,Z,neg_zero,ZMod.val_zero,h]
  · have N : NeZero (toZModPow n a) := ⟨fun H ↦ h ((V a).symm.trans (ZMod.val_eq_zero _ |>.mpr H))⟩
    rw [ite_eq_right h,← V (-a),map_neg,ZMod.val_neg_of_ne_zero,V,
      Nat.sub_add_cancel (appr_lt a n).le]
private lemma negate {p d : ℕ} [Fact p.Prime] (a : ℤ_[p]) (hd : a.padicDigit d ≠ 0)
    (lo : ∀ j < d, a.padicDigit j = 0) (n : ℕ) : (-a).padicDigit n=
      if n<d then 0 else if n=d then p-a.padicDigit n else p-1-a.padicDigit n := by
  have zero (k : ℕ) (L : k≤d) : a.appr k=0 := by
    rw [appr_eq_sum_padicDigit]; apply Finset.sum_eq_zero
    intro j J; rw [lo j (lt_of_lt_of_le (Finset.mem_range.mp J) L),zero_mul]
  have pos (k : ℕ) (L : d<k) : a.appr k≠0 := by
    have M := a.appr_mono (show d+1≤k by omega); rw [appr_succ_eq] at M
    have h : 0<a.padicDigit d*p^d :=
      Nat.mul_pos (Nat.pos_of_ne_zero hd) (pow_pos (Fact.out : p.Prime).pos _)
    omega
  have X := negAppr a n; have Y := negAppr a (n+1); have U := a.appr_succ_eq n
  have V := (-a).appr_succ_eq n; have P : 0<p^n := pow_pos (Fact.out : p.Prime).pos _
  by_cases l : n<d
  · rw [ite_eq_left l]; rw [ite_eq_left (zero _ (by omega))] at Y; nlinarith
  · rw [ite_eq_right l]; rw [ite_eq_right (pos _ (by omega)),pow_succ] at Y
    by_cases e : n=d
    · rw [ite_eq_left e]; rw [ite_eq_left (zero _ (by omega))] at X
      have D : ((-a).padicDigit n+a.padicDigit n)*p^n=p*p^n := by nlinarith only [X,Y,U,V]
      have := Nat.eq_of_mul_eq_mul_right P D; omega
    · rw [ite_eq_right e]; rw [ite_eq_right (pos _ (by omega))] at X
      have D : ((-a).padicDigit n+a.padicDigit n+1)*p^n=p*p^n := by nlinarith only [X,Y,U,V]
      have := Nat.eq_of_mul_eq_mul_right P D; omega
private abbrev negD (n : ℕ) : ℕ := (![2,1,0,1] : Fin 4 → ℕ) (n:Fin 4)
private abbrev posD (n : ℕ) : ℕ := if n=0 then 1 else (![0,1,2,1] : Fin 4 → ℕ) (n:Fin 4)
private lemma streams : ∃ a : ℤ_[3], 5*a = -2 ∧ (∀ n, a.padicDigit n=negD n) ∧
    ∀ n, (-a).padicDigit n=posD n := by
  let R : Fin 4 → ℤ := ![-2,-4,-3,-1]
  have H : ∀ i : Fin 4, R i=5*((![2,1,0,1] : Fin 4 → ℕ) i:ℤ)+3*R (i+1) := by decide +kernel
  obtain ⟨a,A,D⟩ := stream 3 5 (by decide) (fun n ↦ R n) negD
    (fun n ↦ (by decide : ∀ i : Fin 4, (![2,1,0,1] : Fin 4 → ℕ) i < 3) n)
    (fun n ↦ by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,negD] using H n)
  refine ⟨a,A,D,?_⟩; intro n; rw [negate (d:=0) a (by rw [D]; decide) (by omega) n,D]
  by_cases hn : n=0
  · subst n; decide
  · simp only [Nat.not_lt_zero,ite_false,hn,posD,negD]; exact
      (by decide : ∀ i : Fin 4, 3-1-(![2,1,0,1] : Fin 4 → ℕ) i=(![0,1,2,1] : Fin 4 → ℕ) i) n
private lemma tails (s k : ℕ) (K : 0 < k) :
    ((∀ n≥s, negD (n+k)=negD n) ↔ 4∣k) ∧ ((∀ n≥s, posD (n+k)=posD n) ↔ 0<s ∧ 4∣k) := by
  have ch (n i : ℕ) (m : n%4=i%4) : (n:Fin 4)=(i:Fin 4) := Fin.ext m
  have shift (n : ℕ) (D : 4∣k) : ((n+k:ℕ):Fin 4)=(n:Fin 4) := ch _ _ (by omega)
  constructor
  · constructor
    · intro H; have e := H (4*s+2) (by omega)
      have Z := ch (4*s+2) 2 (by omega); simp only [negD,Z] at e
      have q := (by decide : ∀ i : Fin 4, (![2,1,0,1] : Fin 4 → ℕ) i=0 → i.val=2) _ e
      change (4*s+2+k)%4=2 at q; omega
    · intro D n _; simp only [negD,shift n D]
  · constructor
    · intro H; have e := H (4*s+4) (by omega)
      have Z := ch (4*s+4) 0 (by omega)
      simp only [posD,ite_eq_right (by omega : 4*s+4+k≠0),ite_eq_right (by omega : 4*s+4≠0),Z] at e
      have q := (by decide : ∀ i : Fin 4, (![0,1,2,1] : Fin 4 → ℕ) i=0 → i.val=0) _ e
      change (4*s+4+k)%4=0 at q; have d : 4∣k := by omega
      refine ⟨?_,d⟩; by_contra! l; have e := H 0 (by omega); simp only [zero_add] at e
      rw [posD,ite_eq_right K.ne',ch k 0 (by omega)] at e; exact (by decide : 0≠1) e
    · rintro ⟨S,D⟩ n L; simp only [posD,ite_eq_right (by omega : n+k≠0),
        ite_eq_right (by omega : n≠0),shift n D]

/-- **Negating p-adic digits gives two different minimal ternary tails at two fifths.**
The first nonzero digit is negated with a different carry from all later digits.
In increasing place order the negative fraction repeats 2101, while the positive one
starts with 1 and then repeats 1210.

Source: K. Conrad, [*The p-adic expansion of rational numbers*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/rationalsinQp.pdf),
Example 1.1 (p. 1), (2.2) and Example 2.4 (p. 3), which give the negation rule, both expansions,
and that $-2/5$ is purely periodic while $2/5$ is eventually periodic rather than purely
periodic. That 4 is the least period of each tail is derived here. -/
public theorem negation_and_the_minimal_ternary_padic_tails_of_two_fifths :
    (∀ (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (d : ℕ), a.padicDigit d≠0 →
      (∀ n<d, a.padicDigit n=0) → ∀ n, (-a).padicDigit n=
        if n<d then 0 else if n=d then p-a.padicDigit n else p-1-a.padicDigit n) ∧
    ∃ a : ℤ_[3], 5*a = -2 ∧ 5*(-a)=2 ∧
      (∀ n, a.padicDigit n=(![2,1,0,1] : Fin 4 → ℕ) (n:Fin 4)) ∧
      (∀ n, (-a).padicDigit n=if n=0 then 1 else (![0,1,2,1] : Fin 4 → ℕ) (n:Fin 4)) ∧
      (∀ m : ℕ, a.appr m = ∑ n ∈ Finset.range m, (![2,1,0,1] : Fin 4 → ℕ) (n:Fin 4)*3^n) ∧
      (∀ m : ℕ, (-a).appr m = ∑ n ∈ Finset.range m,
        (if n=0 then 1 else (![0,1,2,1] : Fin 4 → ℕ) (n:Fin 4))*3^n) ∧
      ∀ s k : ℕ, 0<k → ((∀ n≥s, a.padicDigit (n+k)=a.padicDigit n) ↔ 4∣k) ∧
        ((∀ n≥s, (-a).padicDigit (n+k)=(-a).padicDigit n) ↔ 0<s ∧ 4∣k) := by
  obtain ⟨a,A,D,E⟩ := streams
  refine ⟨fun _ _ a _ h L ↦ negate a h L,⟨a,A,by linear_combination -A,D,E,?_,?_,?_⟩⟩
  · intro m; simp only [appr_eq_sum_padicDigit,D,negD]
  · intro m; simp only [appr_eq_sum_padicDigit,E,posD]
  · intro s k h; simp only [D,E]; exact tails s k h

end MetaMathlibExt
