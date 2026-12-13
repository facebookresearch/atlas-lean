/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Exact odd and even runs of the shortened Collatz map
-/

namespace CollatzRuns
open Function
private def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private def odds (k n : ℕ) : Prop :=
  ∀ i < k, (T^[i] n) % 2 = 1

private def evens (k n : ℕ) : Prop :=
  ∀ i < k, (T^[i] n) % 2 = 0

private lemma oStep {n : ℕ} (h : n % 2 = 1) : 2 * (T n + 1) = 3 * (n + 1) := by
  dsimp [T]
  split_ifs <;> omega

private lemma eStep {n : ℕ} (h : n % 2 = 0) : 2 * T n = n := by
  simp only [T, h, ite_true]; omega

private lemma splitOdd (k n : ℕ) : odds (k + 1) n ↔ n % 2 = 1 ∧ odds k (T n) := by
  constructor
  · intro h
    exact ⟨h 0 (by omega), fun i hi => (iterate_succ_apply T i n) ▸ h (i + 1) (by omega)⟩
  · rintro ⟨h, j⟩ (_ | i) hi
    · exact h
    · rw [iterate_succ_apply]; exact j i (by omega)

private lemma splitEven (k n : ℕ) : evens (k + 1) n ↔ n % 2 = 0 ∧ evens k (T n) := by
  constructor
  · intro h
    exact ⟨h 0 (by omega), fun i hi => (iterate_succ_apply T i n) ▸ h (i + 1) (by omega)⟩
  · rintro ⟨h, j⟩ (_ | i) hi
    · exact h
    · rw [iterate_succ_apply]; exact j i (by omega)

private lemma oddDiv (k n : ℕ) : odds k n ↔ 2 ^ k ∣ n + 1 := by
  induction k generalizing n with
  | zero => simp [odds]
  | succ k ih =>
    rw [splitOdd, ih, pow_succ]; constructor
    · rintro ⟨o, y, eq⟩; have a := oStep o; rw [eq] at a
      have dvd : 2 ^ k * 2 ∣ 3 * (n + 1) := ⟨y, by rw [← a]; ring⟩
      exact
        (show (2 ^ k * 2).Coprime 3 by
              exact
                ((by decide : Nat.Coprime 2 3).pow_left k).mul_left
                  (by decide)).dvd_of_dvd_mul_left
          dvd
    · rintro ⟨y, eq⟩
      have o : n % 2 = 1 := by have d : 2 ∣ n + 1 := ⟨2 ^ k * y, by rw [eq]; ring⟩; omega
      refine ⟨o, 3 * y, ?_⟩; apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [oStep o, eq]; ring

private lemma evenDiv (k n : ℕ) : evens k n ↔ 2 ^ k ∣ n := by
  induction k generalizing n with
  | zero => simp [evens]
  | succ k ih =>
    rw [splitEven, ih, pow_succ]; constructor
    · rintro ⟨o, y, eq⟩; exact ⟨y, by rw [← eStep o, eq]; ring⟩
    · rintro ⟨y, rfl⟩; have o : ((2 ^ k * 2) * y) % 2 = 0 := by rw [mul_right_comm]; simp
      refine ⟨o, y, ?_⟩; apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [eStep o]; ring

private lemma oddScale {k n : ℕ} (h : odds k n) :
    2 ^ k * (T^[k] n + 1) = 3 ^ k * (n + 1) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨o, s⟩ := (splitOdd k n).mp h
    rw [iterate_succ_apply, pow_succ, pow_succ]
    calc
      _ = 2 * (2 ^ k * (T^[k] (T n) + 1)) := by ring
      _ = _ := by rw [ih s, ← mul_assoc, mul_comm 2, mul_assoc, oStep o]; ring

private lemma evenScale {k n : ℕ} (h : evens k n) : 2 ^ k * T^[k] n = n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨o, s⟩ := (splitEven k n).mp h
    rw [iterate_succ_apply, pow_succ, mul_right_comm, mul_comm _ 2, ih s, eStep o]

private def pattern (k h n : ℕ) : Prop :=
  odds k n ∧ evens h (T^[k] n) ∧ (T^[h] (T^[k] n)) % 2 = 1

private lemma last (h z : ℕ) :
    evens h z ∧ (T^[h] z) % 2 = 1 ↔ z ≡ 2 ^ h [MOD 2 ^ (h + 1)] := by
  rw [pow_succ]; constructor
  · rintro ⟨ev, o⟩; rw [← evenScale ev]
    simpa only [Nat.mul_one] using (show T^[h] z ≡ 1 [MOD 2] from o).mul_left' (2 ^ h)
  · intro eq
    have dv : 2 ^ h ∣ z :=
      Nat.modEq_zero_iff_dvd.mp
        ((eq.of_dvd (dvd_mul_right ..)).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    have ev := (evenDiv h z).mpr dv; refine ⟨ev, ?_⟩; nth_rw 1 [← evenScale ev] at eq
    exact
      (Nat.ModEq.mul_left_cancel' (by positivity : 2 ^ h ≠ 0)
          (show 2 ^ h * T^[h] z ≡ 2 ^ h * 1 [MOD 2 ^ h * 2] by simpa using eq) :
        T^[h] z ≡ 1 [MOD 2])

private lemma arithmetic (k h n : ℕ) :
    pattern k h n ↔
      ∃ u : ℕ, n + 1 = 2 ^ k * u ∧ 3 ^ k * u ≡ 2 ^ h + 1 [MOD 2 ^ (h + 1)] := by
  change odds k n ∧ (evens h (T^[k] n) ∧ _) ↔ _; rw [last]; constructor
  · rintro ⟨ho, he⟩; obtain ⟨u, eq⟩ := (oddDiv k n).mp ho; have s := oddScale ho
    rw [eq, mul_left_comm, Nat.mul_right_inj (by positivity : (2 : ℕ) ^ k ≠ 0)] at s
    exact ⟨u, eq, s ▸ he.add_right 1⟩
  · rintro ⟨u, eq, he⟩; have ho := (oddDiv k n).mpr ⟨u, eq⟩; refine ⟨ho, ?_⟩
    have s := oddScale ho
    rw [eq, mul_left_comm, Nat.mul_right_inj (by positivity : (2 : ℕ) ^ k ≠ 0)] at s
    exact Nat.ModEq.add_right_cancel' 1 (s.symm ▸ he)

private lemma residue (k h : ℕ) (_hk : 0 < k) (hh : 0 < h) :
    ∃ a : ℕ,
      a < 2 ^ (k + h + 1) ∧
        (∀ n : ℕ, pattern k h n ↔ n ≡ a [MOD 2 ^ (k + h + 1)]) ∧
          ∀ d : ℕ, (∀ n : ℕ, pattern k h n ↔ pattern k h (n + d)) ↔ 2 ^ (k + h + 1) ∣ d := by
  let M := 2 ^ (h + 1); let K := 2 ^ k; have mp : 0 < M := by dsimp [M]; positivity
  have kp : 0 < K := by dsimp [K]; positivity
  let instNeMod : NeZero M := ⟨mp.ne'⟩
  have cop : (3 ^ k).Coprime M := ((by decide : Nat.Coprime 3 2).pow_left k).pow_right _
  let z := ZMod.unitOfCoprime (3 ^ k) cop
  let v : ZMod M := (↑z⁻¹ : ZMod M) * (2 ^ h + 1); let u := v.val
  have prod : ((3 ^ k : ℕ) : ZMod M) * (u : ZMod M) = 2 ^ h + 1 := by
    change _ * (v.val : ZMod M) = _
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime (3 ^ k) cop]
    change (z : ZMod M) * ((↑z⁻¹ : ZMod M) * _) = _
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have key : 3 ^ k * u ≡ 2 ^ h + 1 [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast at prod ⊢; exact prod
  have oddU : u % 2 = 1 := by
    have e := key.of_dvd (show 2 ∣ M from dvd_pow_self 2 (by omega))
    change _ % 2 = _ % 2 at e; rw [Nat.mul_mod] at e
    have a : 3 ^ k % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow)
    have b : 2 ^ h % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hh.ne')
    rw [a, one_mul, Nat.mod_mod] at e; omega
  have up : 0 < u := by omega
  let a := K * u - 1; have ap : a + 1 = K * u := Nat.sub_add_cancel (Nat.mul_pos kp up)
  have modEq : 2 ^ (k + h + 1) = K * M := by dsimp [K, M]; rw [← pow_add, Nat.add_assoc]
  have all (n : ℕ) : pattern k h n ↔ n ≡ a [MOD 2 ^ (k + h + 1)] := by
    rw [arithmetic, modEq]; constructor
    · rintro ⟨x, eq, hx⟩
      have e : x ≡ u [MOD M] :=
        Nat.ModEq.cancel_left_of_coprime cop.symm (hx.trans key.symm)
      apply Nat.ModEq.add_right_cancel' 1; rw [eq, ap]; exact e.mul_left' K
    · intro hna; have hplus := hna.add_right 1; rw [ap] at hplus
      have d : K ∣ n + 1 :=
        Nat.modEq_zero_iff_dvd.mp
          ((hplus.of_dvd (dvd_mul_right ..)).trans
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)))
      obtain ⟨x, eq⟩ := d; rw [eq] at hplus
      have e := Nat.ModEq.mul_left_cancel' kp.ne' hplus
      exact ⟨x, eq, (e.mul_left (3 ^ k)).trans key⟩
  refine ⟨a, ?_, all, ?_⟩
  · have ul : u < M := ZMod.val_lt v; rw [modEq]
    have := Nat.mul_lt_mul_of_pos_left ul kp; dsimp [a]; omega
  · intro d; constructor
    · intro hd; have e := (all (a + d)).mp ((hd a).mp ((all a).mpr Nat.ModEq.rfl))
      exact Nat.add_modEq_left_iff.mp e
    · intro hd n; rw [all, all]
      have e : n + d ≡ n [MOD 2 ^ (k + h + 1)] := Nat.add_modEq_left_iff.mpr hd
      exact ⟨fun h => e.trans h, fun h => e.symm.trans h⟩

private lemma oddPrefix {k h n u : ℕ} (p : pattern k h n) (eq : n + 1 = 2 ^ k * u) (j : ℕ)
    (hj : j ≤ k) : T^[j] n + 1 = 3 ^ j * 2 ^ (k - j) * u := by
  have o : odds j n := fun i hi => p.1 i (by omega); have s := oddScale o
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) j); rw [s, eq]
  nth_rw 1 [show k = j + (k - j) by omega]; rw [pow_add]; ring

private lemma exit {k h n u : ℕ} (p : pattern k h n) (eq : n + 1 = 2 ^ k * u) :
    T^[k + h] n = (3 ^ k * u - 1) / 2 ^ h := by
  have s := oddPrefix p eq k (le_refl k)
  rw [Nat.sub_self, pow_zero, mul_one] at s; rw [Nat.add_comm, iterate_add_apply]
  have t := evenScale p.2.1; rw [← s, Nat.add_sub_cancel]
  exact
    (Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < 2) h)).symm.trans
      (congrArg (· / 2 ^ h) t)

/-- **Exact lengths of two successive runs.**
Use the shortened Collatz map, which halves an even input and sends an
odd input to half of its triple plus one. Fix positive lengths $k,h$ and
require $k$ odd steps, then $h$ even steps, then an odd value. This
finite prefix selects one residue class modulo $2^{k+h+1}$, and its
positive periods are exactly the positive multiples of that modulus.
Writing $n+1=2^k u$, the test on $u$ is $3^k u\equiv 2^h+1$
modulo $2^{h+1}$. The exit is $(3^ku-1)/2^h$. At lengths seven and
four the class is 2431 modulo 4096. Nothing is asserted about the
trajectory after that prefix.

Source: Jeffrey C. Lagarias, [The 3x+1 problem: an overview](https://arxiv.org/pdf/2111.02635#page=6),
§3.2, p. 6. The survey gives the odd run starting at one less than a
power of two; the two-run residue and exit are derived here. -/
public theorem joint_odd_and_even_run_lengths_for_accelerated_collatz_steps :
    let T (n : ℕ) := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    let R (k h n : ℕ) :=
      (∀ j < k, (T^[j] n) % 2 = 1) ∧
        (∀ j < h, (T^[j] (T^[k] n)) % 2 = 0) ∧ (T^[h] (T^[k] n)) % 2 = 1
    (∀ k h : ℕ,
        0 < k →
          0 < h →
            (∃ a : ℕ,
                a < 2 ^ (k + h + 1) ∧
                  (∀ n : ℕ, R k h n ↔ n ≡ a [MOD 2 ^ (k + h + 1)]) ∧
                    ∀ d : ℕ, (∀ n : ℕ, R k h n ↔ R k h (n + d)) ↔ 2 ^ (k + h + 1) ∣ d) ∧
              (∀ n : ℕ,
                  R k h n ↔
                    ∃ u : ℕ,
                      n + 1 = 2 ^ k * u ∧ 3 ^ k * u ≡ 2 ^ h + 1 [MOD 2 ^ (h + 1)]) ∧
                ∀ n u : ℕ,
                  R k h n →
                    n + 1 = 2 ^ k * u →
                      (∀ j ≤ k, T^[j] n + 1 = 3 ^ j * 2 ^ (k - j) * u) ∧
                        T^[k + h] n = (3 ^ k * u - 1) / 2 ^ h) ∧
      (∀ n : ℕ, R 7 4 n ↔ n ≡ 2431 [MOD 4096]) := by
  intro _ _; constructor
  · intro k h hk hh
    exact ⟨residue k h hk hh, arithmetic k h, fun _ _ p e => ⟨oddPrefix p e, exit p e⟩⟩
  · obtain ⟨a, _, eq, _⟩ := residue 7 4 (by decide) (by decide)
    have good : pattern 7 4 2431 := (arithmetic ..).mpr ⟨19, by decide, by decide⟩
    have m := (eq 2431).mp good; change 2431 ≡ a [MOD 4096] at m; intro n
    exact (eq n).trans ⟨fun z => z.trans m.symm, fun z => z.trans m⟩


end CollatzRuns
