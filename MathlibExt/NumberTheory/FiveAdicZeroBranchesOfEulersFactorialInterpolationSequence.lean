/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Zero residues of Euler's factorial interpolation sequence at powers of five
-/

namespace EulerFactorial
open Finset
private def b : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + (n + 1) * b n

private def d : ℕ → ℕ
  | 0 => 0
  | n + 1 => b n + (n + 1) * d n

private def btab : Fin 5 → ℕ :=
  ![1, 2, 0, 1, 0]

private def dtab : Fin 5 → ℕ :=
  ![0, 1, 4, 2, 4]

private def rem5 (n : ℕ) : Fin 5 :=
  ⟨n % 5, by omega⟩

private lemma tab (n : ℕ) : b n % 5 = btab (rem5 n) ∧ d n % 5 = dtab (rem5 n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let i := rem5 n
    have s : rem5 (n + 1) = i + 1 := by ext; change (n + 1) % 5 = (n % 5 + 1) % 5; omega
    have key :
      ∀ i : Fin 5,
        (1 + (i.val + 1) * btab i) % 5 = btab (i + 1) ∧
          (btab i + (i.val + 1) * dtab i) % 5 = dtab (i + 1) :=
      by decide
    have hb : b n ≡ btab i [MOD 5] := by
      change _ % 5 = _ % 5; rw [ih.1]
      exact (Nat.mod_eq_of_lt ((by decide : ∀ i : Fin 5, btab i < 5) i)).symm
    have hd : d n ≡ dtab i [MOD 5] := by
      change _ % 5 = _ % 5; rw [ih.2]
      exact (Nat.mod_eq_of_lt ((by decide : ∀ i : Fin 5, dtab i < 5) i)).symm
    have m : n + 1 ≡ i.val + 1 [MOD 5] := (Nat.mod_modEq n 5).symm.add_right 1
    rw [b, d, s]
    exact
      ⟨Eq.trans (show _ % 5 = _ % 5 from (m.mul hb).add_left 1) (key i).1,
        Eq.trans (show _ % 5 = _ % 5 from hb.add (m.mul hd)) (key i).2⟩

private lemma zero5 (n : ℕ) : 5 ∣ b n ↔ n % 5 = 2 ∨ n % 5 = 4 := by
  rw [Nat.dvd_iff_mod_eq_zero, (tab n).1]
  exact (by decide : ∀ i : Fin 5, btab i = 0 ↔ i.val = 2 ∨ i.val = 4) (rem5 n)

private lemma dz (n : ℕ) (z : 5 ∣ b n) : d n ≡ 4 [MOD 5] := by
  change d n % 5 = 4
  rw [(tab n).2]
  exact
    (by decide : ∀ i : Fin 5, btab i = 0 → dtab i = 4) (rem5 n)
      ((tab n).1.symm.trans (Nat.mod_eq_zero_of_dvd z))

private lemma taylor (M j n : ℕ) (dvd : 5 ∣ M) :
    b (n + M * j) ≡ b n + M * j * d n [MOD 5 * M] := by
  induction n with
  | zero =>
    simp only [zero_add, b, d, mul_zero, add_zero]
    cases eq : M * j with
    | zero => rfl
    | succ k =>
      rw [b]; apply Nat.add_modEq_left_iff.mpr
      have modk : k % 5 = 4 := by
        have h := dvd.trans (dvd_mul_right M j); rw [eq] at h
        omega
      have z5 : 5 ∣ b k := (zero5 k).mpr (Or.inr modk); obtain ⟨l, h⟩ := z5; use j * l
      rw [← eq, h]; ring
  | succ n ih =>
    rw [show n + 1 + M * j = (n + M * j) + 1 by
    omega, b, b, d]
    have e := ih.mul_left (n + M * j + 1); apply (e.add_left 1).trans; let u := M * j
    change 1 + (n + u + 1) * (b n + u * d n) ≡ _ [MOD 5 * M]
    rw [show
        1 + (n + u + 1) * (b n + u * d n) =
          (1 + (n + 1) * b n + u * (b n + (n + 1) * d n)) + u * (u * d n)
        by
    ring]
    apply Nat.add_modEq_left_iff.mpr; obtain ⟨l, hl⟩ := dvd; use l * j * j * d n
    dsimp [u]; rw [hl]; ring

private lemma period (k n j : ℕ) (pos : 0 < k) : b (n + 5 ^ k * j) ≡ b n [MOD 5 ^ k] := by
  have v := taylor (5 ^ k) j n (dvd_pow_self 5 pos.ne')
  have u := v.of_dvd (dvd_mul_left (5 ^ k) 5); apply u.trans
  apply Nat.add_modEq_left_iff.mpr; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _

private lemma digit (k n j : ℕ) (pos : 0 < k) (z : 5 ^ k ∣ b n) :
    5 ^ (k + 1) ∣ b (n + 5 ^ k * j) ↔ (b n / 5 ^ k + 4 * j) % 5 = 0 := by
  let M := 5 ^ k; have dvd : 5 ∣ M := dvd_pow_self 5 pos.ne'
  have d4 := dz n (dvd.trans z); have tr := taylor M j n dvd
  rw [show 5 ^ (k + 1) = 5 * M by
  dsimp [M]; ring, ← Nat.modEq_zero_iff_dvd]
  have eq : b n = M * (b n / M) := (Nat.mul_div_cancel' z).symm
  have tr' : b (n + M * j) ≡ M * (b n / M + j * d n) [MOD M * 5] := by
    rw [mul_comm M 5]
    rw [mul_add, ← eq, ← mul_assoc]; exact tr
  have cond : b (n + M * j) ≡ 0 [MOD 5 * M] ↔ b n / M + j * d n ≡ 0 [MOD 5] := by
    rw [mul_comm 5 M]
    apply
      Iff.trans (b := M * (b n / M + j * d n) ≡ 0 [MOD M * 5])
        ⟨fun h => tr'.symm.trans h, fun h => tr'.trans h⟩
    simpa only [mul_zero] using
      (Nat.ModEq.mul_left_cancel_iff' (by dsimp [M]; positivity : M ≠ 0) (a :=
        b n / M + j * d n) (b := 0) (m := 5))
  change b (n + M * j) ≡ 0 [MOD 5 * M] ↔ _; rw [cond]
  change (b n / M + j * d n) % 5 = 0 ↔ _; have h := (d4.mul_left j).add_left (b n / M)
  rw [mul_comm j 4] at h; rw [show (b n / M + j * d n) % 5 = _ from h]

private lemma falling (n : ℕ) : b n = ∑ j ∈ range (n + 1), n.descFactorial j := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [b, ih, sum_range_succ' (fun i => (n + 1).descFactorial i) (n + 1),
      Nat.descFactorial_zero, add_comm 1, mul_sum]
    congr 1; apply sum_congr rfl; intro i _; rw [Nat.succ_descFactorial_succ]

private def root (s : Bool) : ℕ → ℕ
  | 0 => if s then 4 else 2
  | k + 1 =>
    let a := root s k
    let M := 5 ^ (k + 1)
    a + M * ((b a / M) % 5)

private lemma reduced (k n : ℕ) (p : 0 < k) : 5 ^ k ∣ b n ↔ 5 ^ k ∣ b (n % 5 ^ k) := by
  have t := period k (n % 5 ^ k) (n / 5 ^ k) p; rw [Nat.mod_add_div] at t
  exact t.dvd_iff (dvd_refl _)

private lemma digitIff (k a j : ℕ) (z : 5 ^ (k + 1) ∣ b a) :
    5 ^ (k + 2) ∣ b (a + 5 ^ (k + 1) * j) ↔ j % 5 = (b a / 5 ^ (k + 1)) % 5 := by
  rw [digit (k + 1) a j (by omega) z]; omega

private lemma branches (k : ℕ) (s : Bool) :
    root s k < 5 ^ (k + 1) ∧
      5 ^ (k + 1) ∣ b (root s k) ∧ root s k % 5 = (if s then 4 else 2) := by
  induction k with
  | zero => cases s <;> decide
  | succ k ih =>
    let a := root s k; let M := 5 ^ (k + 1); let j := b a / M % 5
    have j5 : j < 5 := Nat.mod_lt _ (by decide); have h0 := ih.1; change a < M at h0
    have mp : 0 < M := by dsimp [M]; positivity
    change a + M * j < 5 ^ (k + 1 + 1) ∧ _; rw [pow_succ]
    refine
      ⟨by
        have h := Nat.mul_le_mul_left M (show j + 1 ≤ 5 by omega)
        rw [Nat.mul_succ] at h; omega, ?_, ?_⟩
    · change M * 5 ∣ b (a + M * j); exact (digitIff k a j ih.2.1).mpr (Nat.mod_mod ..)
    · change (a + M * j) % 5 = _
      have dv : 5 ∣ M * j :=
        (dvd_pow_self 5 (by omega : k + 1 ≠ 0)).trans (dvd_mul_right ..)
      simpa only [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, add_zero, Nat.mod_mod] using
        ih.2.2

private lemma classify (k n : ℕ) :
    5 ^ (k + 1) ∣ b n ↔ ∃ s : Bool, n % 5 ^ (k + 1) = root s k := by
  induction k generalizing n with
  | zero =>
    rw [pow_one, zero5]; constructor
    · rintro (e | e)
      · exact ⟨false, e⟩
      · exact ⟨true, e⟩
    · rintro ⟨s, e⟩; cases s
      · exact Or.inl e
      · exact Or.inr e
  | succ k ih =>
    let M := 5 ^ (k + 1); let a := n % M; let j := n / M
    have mp : 0 < M := by dsimp [M]; positivity
    have decomp : n = a + M * j := (Nat.mod_add_div ..).symm
    have small : a < M := Nat.mod_lt _ mp
    constructor
    · intro h; have prev : M ∣ b n := (pow_dvd_pow 5 (by omega : k + 1 ≤ k + 2)).trans h
      obtain ⟨s, e⟩ := (ih n).mp prev; change a = root s k at e
      have z : M ∣ b a := e ▸ (branches k s).2.1
      have h' : 5 ^ (k + 2) ∣ b (a + M * j) := decomp ▸ h
      have dj := (digitIff k a j z).mp h'; refine ⟨s, ?_⟩
      change n % (M * 5) = root s k + M * ((b (root s k) / M) % 5); rw [← e, ← dj]
      conv_lhs => rw [decomp]; skip
      have z' : a + M * (j % 5) < M * 5 := by
        have h := Nat.mul_le_mul_left M (show j % 5 + 1 ≤ 5 by omega)
        rw [Nat.mul_succ] at h; omega
      have eq : a + M * j ≡ a + M * (j % 5) [MOD M * 5] :=
        ((Nat.mod_modEq j 5).symm.mul_left' M).add_left a
      exact Eq.trans eq (Nat.mod_eq_of_lt z')
    · rintro ⟨s, e⟩; rw [reduced (k + 2) n (by omega), e]; exact (branches (k + 1) s).2.1

private lemma least (k t : ℕ) :
    (∀ n : ℕ, 5 ^ (k + 1) ∣ b n ↔ 5 ^ (k + 1) ∣ b (n + t)) ↔ 5 ^ (k + 1) ∣ t := by
  let M := 5 ^ (k + 1); have dv : 5 ∣ M := dvd_pow_self 5 (by omega); constructor
  · intro per
    have both (s : Bool) : ∃ j : Bool, (root s k + t) % M = root j k :=
      (classify k _).mp ((per _).mp (branches k s).2.1)
    have red (s j : Bool) (e : (root s k + t) % M = root j k) :
      (if s then 4 else 2) + t ≡ (if j then 4 else 2) [MOD 5] := by
      have h : root s k + t ≡ root j k [MOD M] := by
        rw [Nat.ModEq, e, Nat.mod_eq_of_lt (branches k j).1]
      have z := h.of_dvd dv; change _ % 5 = _ % 5 at z
      rw [Nat.add_mod, (branches k s).2.2, (branches k j).2.2] at z
      cases s <;> cases j <;> norm_num [Nat.ModEq, Nat.add_mod] at z ⊢ <;> exact z
    obtain ⟨j, e⟩ := both false; obtain ⟨l, f⟩ := both true; have z := red false j e
    have u := red true l f
    have jf : j = false := by cases j <;> cases l <;> simp [Nat.ModEq] at z u ⊢ <;> omega
    subst j; apply Nat.add_modEq_left_iff.mp
    change (root false k + t) % M = root false k % M
    rw [e, Nat.mod_eq_of_lt (branches k false).1]
  · rintro ⟨j, rfl⟩ n; exact ((period (k + 1) n j (by omega)).dvd_iff (dvd_refl _)).symm

private lemma twoRoots (k : ℕ) :
    ((range (5 ^ (k + 1))).filter (fun n => 5 ^ (k + 1) ∣ b n)) =
      {root false k, root true k} := by
  ext n; rw [mem_filter, mem_range, mem_insert, mem_singleton, classify]; constructor
  · rintro ⟨lo, s, e⟩; rw [Nat.mod_eq_of_lt lo] at e; cases s
    · exact Or.inl e
    · exact Or.inr e
  · rintro (rfl | rfl) <;>
      first
      | exact ⟨(branches k false).1, false, Nat.mod_eq_of_lt (branches k false).1⟩
      | exact ⟨(branches k true).1, true, Nat.mod_eq_of_lt (branches k true).1⟩

/-- **Two zero classes for Euler’s factorial recurrence at five.**
Let $b_0=1$ and $b_{n+1}=1+(n+1)b_n$. Then
$b_n=\sum_{j=0}^n n(n-1)\cdots(n-j+1)$, with empty product one.
For $M=5^k$ and $k\ge1$, exactly two classes $a$ satisfy $M\mid b_a$.
Each such $a$ lifts to $a+Mt$ modulo $5M$ exactly when
$t\equiv b_a/M\pmod 5$. The two starting classes 2 and 4 lift to 7 and
19 modulo 25, then to 82 and 19 modulo 125, respectively. A shift $t$
preserves the zero predicate for all indices if and only if $M\mid t$.
Thus its least positive period is $M$.

Source: Jeffrey C. Lagarias, [Euler’s constant: Euler’s work and modern developments](https://arxiv.org/pdf/1303.1856#page=23),
§2.5, p. 23, Euler’s second method. The index here starts at zero for
the survey’s first value. The zero classes and lifting rule are derived
from the finite integer recurrence. -/
public theorem five_adic_zero_branches_of_eulers_factorial_interpolation_sequence :
    ∀ B : ℕ → ℕ,
      B 0 = 1 →
        (∀ n, B (n + 1) = 1 + (n + 1) * B n) →
          (∀ n, B n = ∑ j ∈ range (n + 1), n.descFactorial j) ∧
            ∃ R : Bool → ℕ → ℕ,
              R false 0 = 2 ∧
                R true 0 = 4 ∧
                  R false 1 = 7 ∧
                    R true 1 = 19 ∧
                      R false 2 = 82 ∧
                        R true 2 = 19 ∧
                          ∀ k : ℕ,
                            let M := 5 ^ (k + 1)
                            (∀ s, R s (k + 1) = R s k + M * ((B (R s k) / M) % 5)) ∧
                              (∀ s, R s k < M ∧ R s k % 5 = if s then 4 else 2) ∧
                                (∀ n, M ∣ B n ↔ ∃ s : Bool, n % M = R s k) ∧
                                  ((range M).filter (fun n => M ∣ B n)).card = 2 ∧
                                    (∀ a j : ℕ,
                                        M ∣ B a →
                                          (5 * M ∣ B (a + M * j) ↔
                                            j % 5 = (B a / M) % 5)) ∧
                                      ∀ t : ℕ,
                                        (∀ n : ℕ, M ∣ B n ↔ M ∣ B (n + t)) ↔ M ∣ t := by
  intro B h0 hs
  have eq : B = b := by
    funext n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hs, ih, b]
  subst B
  refine
    ⟨falling, root, rfl, rfl, by decide, by decide, by decide +kernel, by decide +kernel,
      ?_⟩
  intro k M
  refine
    ⟨fun _ => rfl, fun s => ⟨(branches k s).1, (branches k s).2.2⟩, classify k, ?_, ?_,
      least k⟩
  · change ((range (5 ^ (k + 1))).filter _).card = 2; rw [twoRoots]
    have ne : root false k ≠ root true k := by
      intro h; have g := congrArg (· % 5) h
      rw [(branches k false).2.2, (branches k true).2.2] at g; contradiction
    simp [ne]
  · intro a j z; rw [show 5 * M = 5 ^ (k + 2) by dsimp [M]; ring]; exact digitIff k a j z


end EulerFactorial
