/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.NumberTheory.NicomacheanTranslations
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive integer roots of the Nicomachean factor for `s = 1, 2`

For `α(n, s, a) = 2n^2 + na - a^2 + n(n-1)(s-s^2)/2 - (n-1)as` and `n ≥ 1`,
`nicomacheanAlpha_posIntRoot_iff` states: `α(n, 1, h) = 0` for some positive integer `h`
iff `2n^2 = k(k+1)` for some natural number `k`; `α(n, 2, h) = 0` for some positive integer
`h` iff `n = F_{2k}` for some `k ≥ 1`; and in the latter case every positive integer root
`h` equals `F_{2k-1} + 1`.

## References

- Seon-Hong Kim and Kenneth B. Stolarsky, *Translations and Extensions of the Nicomachean
  Identity*, Journal of Integer Sequences 27 (2024), Article 24.6.3, Proposition 9
  (`jis-2024-24.6.3-prop-9`).
-/

namespace MetaMathlibExt

private theorem cassini (n : ℕ) :
    ((Nat.fib (n + 1) : ℤ)) ^ 2 - (Nat.fib n : ℤ) * (Nat.fib (n + 2) : ℤ)
      = (-1 : ℤ) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e1 : ((Nat.fib (n + 1 + 2) : ℤ))
        = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 1 + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := n + 1)
    have e2 : ((Nat.fib (n + 1 + 1) : ℤ))
        = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := n)
    have hpow : (-1 : ℤ) ^ (n + 1) = -(-1 : ℤ) ^ n := by ring
    rw [hpow]
    linear_combination -ih - (Nat.fib (n + 1) : ℤ) * e1 + (Nat.fib (n + 1 + 1) : ℤ) * e2

private theorem fib_two_mul_add_one_eq (k : ℕ) (hk : 1 ≤ k) :
    ((Nat.fib (2 * k + 1) : ℤ)) = (Nat.fib (2 * k - 1) : ℤ) + (Nat.fib (2 * k) : ℤ) := by
  have h := Nat.fib_add_two (n := 2 * k - 1)
  have heq1 : 2 * k - 1 + 2 = 2 * k + 1 := by omega
  have heq2 : 2 * k - 1 + 1 = 2 * k := by omega
  rw [heq1, heq2] at h
  exact_mod_cast h

private theorem fib_mul_succ_sub_sq (k : ℕ) (hk : 1 ≤ k) :
    (Nat.fib (2 * k - 1) : ℤ) * (Nat.fib (2 * k + 1) : ℤ) - ((Nat.fib (2 * k) : ℤ)) ^ 2
      = 1 := by
  have h2k : 2 * k - 1 + 1 = 2 * k := by omega
  have h2k2 : 2 * k - 1 + 2 = 2 * k + 1 := by omega
  have h := cassini (2 * k - 1)
  rw [h2k, h2k2] at h
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  rw [hodd.neg_one_pow] at h
  linarith

private theorem fib_even_sq_identity (k : ℕ) (hk : 1 ≤ k) :
    (2 * (Nat.fib (2 * k - 1) : ℤ) + (Nat.fib (2 * k) : ℤ)) ^ 2
      = 5 * ((Nat.fib (2 * k) : ℤ)) ^ 2 + 4 := by
  have h := fib_mul_succ_sub_sq k hk
  rw [fib_two_mul_add_one_eq k hk] at h
  linear_combination 4 * h

private theorem fib_even_sq_identity_nat (k : ℕ) (hk : 1 ≤ k) :
    (2 * Nat.fib (2 * k - 1) + Nat.fib (2 * k)) ^ 2
      = 5 * (Nat.fib (2 * k)) ^ 2 + 4 := by
  have hEZ := fib_even_sq_identity k hk
  have hcast : (((2 * Nat.fib (2 * k - 1) + Nat.fib (2 * k) : ℕ)) : ℤ)
      = 2 * (Nat.fib (2 * k - 1) : ℤ) + (Nat.fib (2 * k) : ℤ) := by
    push_cast
    ring
  have h : (((2 * Nat.fib (2 * k - 1) + Nat.fib (2 * k) : ℕ)) : ℤ) ^ 2
      = 5 * (((Nat.fib (2 * k) : ℕ)) : ℤ) ^ 2 + 4 := by
    rw [hcast]
    exact hEZ
  exact_mod_cast h

private theorem sq_mod_two (x : ℕ) : x ^ 2 % 2 = x % 2 := by
  have h2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hpm : x ^ 2 % 2 = ((x % 2) ^ 2) % 2 := Nat.pow_mod x 2 2
  rcases h2 with h0 | h1
  · simp [hpm, h0]
  · simp [hpm, h1]

private theorem parity_of_sq_eq (n m : ℕ) (hsq : m ^ 2 = 5 * n ^ 2 + 4) :
    m % 2 = n % 2 := by
  have hsq2 := congrArg (fun x => x % 2) hsq
  have h54 : (5 * n ^ 2 + 4) % 2 = n ^ 2 % 2 := by omega
  rw [h54, sq_mod_two, sq_mod_two] at hsq2
  exact hsq2

private theorem alpha_one_root_iff (n h : ℕ) :
    nicomacheanAlpha n 1 h = 0 ↔ h ^ 2 = 2 * n ^ 2 + h := by
  have h1 := (nicomacheanAlpha_one_two_three (n : ℚ) (h : ℚ)).1
  have hcast : 2 * (n : ℚ) ^ 2 + (h : ℚ) - (h : ℚ) ^ 2
      = (((2 * (n : ℤ) ^ 2 + (h : ℤ) - (h : ℤ) ^ 2 : ℤ)) : ℚ) := by
    push_cast
    ring
  rw [h1, hcast, Int.cast_eq_zero]
  constructor
  · intro hh
    have h' : (h : ℤ) ^ 2 = 2 * (n : ℤ) ^ 2 + (h : ℤ) := by linarith
    exact_mod_cast h'
  · intro hh
    have h' : (h : ℤ) ^ 2 = 2 * (n : ℤ) ^ 2 + (h : ℤ) := by exact_mod_cast hh
    linarith

private theorem alpha_two_root_iff (n h : ℕ) :
    nicomacheanAlpha n 2 h = 0 ↔
      (h : ℤ) ^ 2 + ((n : ℤ) - 2) * (h : ℤ) - (n : ℤ) * ((n : ℤ) + 1) = 0 := by
  have h2 := (nicomacheanAlpha_one_two_three (n : ℚ) (h : ℚ)).2.1
  have hcast : (n : ℚ) ^ 2 + (1 - (h : ℚ)) * (n : ℚ) - (h : ℚ) ^ 2 + 2 * (h : ℚ)
      = ((((n : ℤ) ^ 2 + (1 - (h : ℤ)) * (n : ℤ) - (h : ℤ) ^ 2 + 2 * (h : ℤ) : ℤ)) : ℚ) := by
    push_cast
    ring
  rw [h2, hcast, Int.cast_eq_zero]
  constructor <;> intro h <;> linear_combination -h

private theorem alpha_one_exists_iff (n : ℕ) :
    (∃ h : ℕ, 0 < h ∧ nicomacheanAlpha n 1 h = 0)
      ↔ ∃ k : ℕ, 2 * n ^ 2 = k * (k + 1) := by
  constructor
  · rintro ⟨h, hh, hroot⟩
    have hnat : h ^ 2 = 2 * n ^ 2 + h := (alpha_one_root_iff n h).mp hroot
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, (Nat.sub_add_cancel hh).symm⟩
    refine ⟨j, ?_⟩
    have hsq : (j + 1) ^ 2 = j * (j + 1) + (j + 1) := by ring
    omega
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, Nat.succ_pos k, ?_⟩
    rw [alpha_one_root_iff]
    have hsq : (k + 1) ^ 2 = k * (k + 1) + (k + 1) := by ring
    rw [hsq, hk]

private theorem sq_of_alpha_two_root (n h : ℕ) (hn : 1 ≤ n) (hh : 0 < h)
    (hroot : nicomacheanAlpha n 2 h = 0) :
    ∃ m : ℕ, m ^ 2 = 5 * n ^ 2 + 4 := by
  have hZ := (alpha_two_root_iff n h).mp hroot
  have hsq : (2 * (h : ℤ) + (n : ℤ) - 2) ^ 2 = 5 * (n : ℤ) ^ 2 + 4 := by
    linear_combination 4 * hZ
  have hnn : (0 : ℤ) ≤ 2 * (h : ℤ) + (n : ℤ) - 2 := by
    have hhZ : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
    have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    linarith
  refine ⟨(2 * (h : ℤ) + (n : ℤ) - 2).toNat, ?_⟩
  have hnat : ((((2 * (h : ℤ) + (n : ℤ) - 2).toNat : ℕ)) : ℤ)
      = 2 * (h : ℤ) + (n : ℤ) - 2 :=
    Int.toNat_of_nonneg hnn
  have h : ((((2 * (h : ℤ) + (n : ℤ) - 2).toNat : ℕ)) : ℤ) ^ 2
      = 5 * ((n : ℕ) : ℤ) ^ 2 + 4 := by
    rw [hnat]
    exact hsq
  exact_mod_cast h

private theorem alpha_two_root_of_sq (n m : ℕ) (_hn : 1 ≤ n) (hsq : m ^ 2 = 5 * n ^ 2 + 4) :
    ∃ h : ℕ, 0 < h ∧ nicomacheanAlpha n 2 h = 0 := by
  have hmod : m % 2 = n % 2 := parity_of_sq_eq n m hsq
  have hpar : 2 ∣ (m : ℤ) - (n : ℤ) + 2 := by omega
  obtain ⟨H, hH⟩ := hpar
  have hsqZ : (m : ℤ) ^ 2 = 5 * (n : ℤ) ^ 2 + 4 := by exact_mod_cast hsq
  have hmn : n < m := by
    by_contra hcon
    have hle : m ≤ n := le_of_not_gt hcon
    have hpow := Nat.pow_le_pow_left hle 2
    omega
  have hH1 : 1 ≤ H := by
    have hmnZ : (n : ℤ) < (m : ℤ) := by exact_mod_cast hmn
    omega
  refine ⟨H.toNat, by omega, ?_⟩
  have hHnat : ((H.toNat : ℕ) : ℤ) = H :=
    Int.toNat_of_nonneg (by omega)
  rw [alpha_two_root_iff, hHnat]
  have h4 : 4 * ((H : ℤ) ^ 2 + ((n : ℤ) - 2) * H - (n : ℤ) * ((n : ℤ) + 1)) = 0 := by
    linear_combination (-(2 * H + (m : ℤ) + (n : ℤ) - 2)) * hH + hsqZ
  linarith

private theorem fib_two_mul_of_sq : ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), m ^ 2 = 5 * n ^ 2 + 4 →
    ∃ k : ℕ, 1 ≤ k ∧ n = Nat.fib (2 * k) := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn m hsq
  have hmod : m % 2 = n % 2 := parity_of_sq_eq n m hsq
  have hsqZ : (m : ℤ) ^ 2 = 5 * (n : ℤ) ^ 2 + 4 := by exact_mod_cast hsq
  have h53 : 5 * n < 3 * m := by
    by_contra hcon
    have hle : 3 * m ≤ 5 * n := le_of_not_gt hcon
    have hpow := Nat.pow_le_pow_left hle 2
    have e1 : (3 * m) ^ 2 = 9 * m ^ 2 := by ring
    have e2 : (5 * n) ^ 2 = 25 * n ^ 2 := by ring
    omega
  have hm3 : m ≤ 3 * n := by
    by_contra hcon
    have hlt : 3 * n < m := not_le.mp hcon
    have hle : 3 * n + 1 ≤ m := by omega
    have hpow := Nat.pow_le_pow_left hle 2
    have e : (3 * n + 1) ^ 2 = 9 * n ^ 2 + 6 * n + 1 := by ring
    omega
  have hnm : n < m := by omega
  have hparM : 2 ∣ 3 * (m : ℤ) - 5 * (n : ℤ) := by omega
  have hparN : 2 ∣ 3 * (n : ℤ) - (m : ℤ) := by omega
  obtain ⟨M', hM'⟩ := hparM
  obtain ⟨N', hN'⟩ := hparN
  have hM'pos : 0 < M' := by
    have h1 : (5 : ℤ) * (n : ℤ) < 3 * (m : ℤ) := by exact_mod_cast h53
    omega
  have hN'nn : 0 ≤ N' := by
    have h1 : (m : ℤ) ≤ 3 * (n : ℤ) := by exact_mod_cast hm3
    omega
  have hN'lt : N' < (n : ℤ) := by
    have h1 : (n : ℤ) < (m : ℤ) := by exact_mod_cast hnm
    omega
  have hsq' : M' ^ 2 = 5 * N' ^ 2 + 4 := by
    have h16 : (2 * M') ^ 2 - 5 * (2 * N') ^ 2 = 16 := by
      rw [← hM', ← hN']
      linear_combination 4 * hsqZ
    linarith
  have hM'nat : ((M'.toNat : ℕ) : ℤ) = M' := Int.toNat_of_nonneg (le_of_lt hM'pos)
  have hN'nat : ((N'.toNat : ℕ) : ℤ) = N' := Int.toNat_of_nonneg hN'nn
  have hN'ltN : N'.toNat < n := by
    have h : ((N'.toNat : ℕ) : ℤ) < (n : ℤ) := by
      rw [hN'nat]
      exact hN'lt
    exact_mod_cast h
  have hsqN : M'.toNat ^ 2 = 5 * N'.toNat ^ 2 + 4 := by
    have h : ((M'.toNat : ℕ) : ℤ) ^ 2 = 5 * (((N'.toNat : ℕ)) : ℤ) ^ 2 + 4 := by
      rw [hM'nat, hN'nat]
      exact hsq'
    exact_mod_cast h
  by_cases h0 : N'.toNat = 0
  · have hN'0 : N' = 0 := by omega
    have hm3n : (m : ℤ) = 3 * (n : ℤ) := by linarith
    have hm3nN : m = 3 * n := by exact_mod_cast hm3n
    have hn2 : n ^ 2 = 1 := by
      have e : (3 * n) ^ 2 = 9 * n ^ 2 := by ring
      rw [← hm3nN] at e
      omega
    have hn1 : n = 1 := by
      by_contra hcon
      have h2le : 2 ≤ n := by omega
      have hpow := Nat.pow_le_pow_left h2le 2
      norm_num at hpow
      omega
    refine ⟨1, le_rfl, ?_⟩
    rw [hn1]
    decide
  · have hpos : 1 ≤ N'.toNat := Nat.pos_of_ne_zero h0
    obtain ⟨k', hk'1, hk'eq⟩ := ih N'.toNat hN'ltN hpos M'.toNat hsqN
    have hM'eqZ : M' = 2 * (Nat.fib (2 * k' - 1) : ℤ) + (Nat.fib (2 * k') : ℤ) := by
      have hsqM : M' ^ 2
          = (2 * (Nat.fib (2 * k' - 1) : ℤ) + (Nat.fib (2 * k') : ℤ)) ^ 2 := by
        rw [hsq']
        have hNb : (N' : ℤ) = ((Nat.fib (2 * k') : ℕ) : ℤ) := by
          rw [← hN'nat, hk'eq]
        rw [hNb]
        exact (fib_even_sq_identity k' hk'1).symm
      have hposL : (0 : ℤ)
          < 2 * (Nat.fib (2 * k' - 1) : ℤ) + (Nat.fib (2 * k') : ℤ) := by
        have hfib : (0 : ℤ) < (Nat.fib (2 * k' - 1) : ℤ) := by
          have hposfib : 0 < Nat.fib (2 * k' - 1) := by
            rw [Nat.fib_pos]
            omega
          exact_mod_cast hposfib
        have hnn : (0 : ℤ) ≤ (Nat.fib (2 * k') : ℤ) := by
          exact_mod_cast Nat.zero_le _
        linarith
      have hmul : (M' - (2 * (Nat.fib (2 * k' - 1) : ℤ) + (Nat.fib (2 * k') : ℤ)))
          * (M' + (2 * (Nat.fib (2 * k' - 1) : ℤ) + (Nat.fib (2 * k') : ℤ))) = 0 := by
        linear_combination hsqM
      rcases mul_eq_zero.mp hmul with hsub | hadd
      · linarith
      · exfalso
        linarith
    have hasc : 2 * (n : ℤ) = M' + 3 * N' := by linarith
    have e1 : Nat.fib (2 * (k' + 1)) = Nat.fib (2 * k') + Nat.fib (2 * k' + 1) := by
      have h := Nat.fib_add_two (n := 2 * k')
      have heq : 2 * (k' + 1) = 2 * k' + 2 := by ring
      rw [heq]
      exact h
    have e2 : Nat.fib (2 * k' + 1) = Nat.fib (2 * k' - 1) + Nat.fib (2 * k') := by
      have h := Nat.fib_add_two (n := 2 * k' - 1)
      have heq1 : 2 * k' - 1 + 2 = 2 * k' + 1 := by omega
      have heq2 : 2 * k' - 1 + 1 = 2 * k' := by omega
      rw [heq1, heq2] at h
      exact h
    have hfib2 : ((Nat.fib (2 * (k' + 1)) : ℕ) : ℤ)
        = (Nat.fib (2 * k' - 1) : ℤ) + 2 * (Nat.fib (2 * k') : ℤ) := by
      have e1Z : ((Nat.fib (2 * (k' + 1)) : ℕ) : ℤ)
          = (Nat.fib (2 * k') : ℤ) + (Nat.fib (2 * k' + 1) : ℤ) := by
        exact_mod_cast e1
      have e2Z : ((Nat.fib (2 * k' + 1) : ℕ) : ℤ)
          = (Nat.fib (2 * k' - 1) : ℤ) + (Nat.fib (2 * k') : ℤ) := by
        exact_mod_cast e2
      linarith
    refine ⟨k' + 1, by omega, ?_⟩
    have hNb : (N' : ℤ) = ((Nat.fib (2 * k') : ℕ) : ℤ) := by
      rw [← hN'nat, hk'eq]
    have hnZ : (n : ℤ) = ((Nat.fib (2 * (k' + 1)) : ℕ) : ℤ) := by
      linarith
    exact_mod_cast hnZ

private theorem alpha_two_root_unique (n : ℕ) (hn : 1 ≤ n) (k h : ℕ) (hk : 1 ≤ k)
    (hkn : n = Nat.fib (2 * k)) (hh : 0 < h) (hroot : nicomacheanAlpha n 2 h = 0) :
    h = Nat.fib (2 * k - 1) + 1 := by
  have hLroot : nicomacheanAlpha n 2 (Nat.fib (2 * k - 1) + 1 : ℕ) = 0 := by
    rw [alpha_two_root_iff]
    have hsum := fib_two_mul_add_one_eq k hk
    have hcass := fib_mul_succ_sub_sq k hk
    rw [hsum] at hcass
    have hcast : ((((Nat.fib (2 * k - 1) + 1 : ℕ))) : ℤ)
        = (Nat.fib (2 * k - 1) : ℤ) + 1 := by
      push_cast
      ring
    rw [hkn, hcast]
    linear_combination hcass
  have hrootZ := (alpha_two_root_iff n h).mp hroot
  have hLrootZ := (alpha_two_root_iff n _).mp hLroot
  have hfactor : ((h : ℤ) - (((Nat.fib (2 * k - 1) + 1 : ℕ)) : ℤ))
      * ((h : ℤ) + (((Nat.fib (2 * k - 1) + 1 : ℕ)) : ℤ) + (n : ℤ) - 2) = 0 := by
    linear_combination hrootZ - hLrootZ
  rcases mul_eq_zero.mp hfactor with hsub | hadd
  · have hEq : (h : ℤ) = (((Nat.fib (2 * k - 1) + 1 : ℕ)) : ℤ) := by linarith
    exact_mod_cast hEq
  · exfalso
    have hhZ : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
    have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hLZ : (1 : ℤ) ≤ (((Nat.fib (2 * k - 1) + 1 : ℕ)) : ℤ) := by
      have h1 : 1 ≤ Nat.fib (2 * k - 1) + 1 := by omega
      exact_mod_cast h1
    linarith

/-- **Positive integer roots of the Nicomachean factor for $s = 1, 2$.** Let
$\alpha(n, s, a) = 2n^2 + na - a^2 + n(n-1)(s - s^2)/2 - (n-1)as$ and let $F_0 = 0$, $F_1 = 1$,
$F_{k+2} = F_{k+1} + F_k$ be the Fibonacci numbers. Let $n \ge 1$ be a natural number. Then
$\alpha(n, 1, h) = 0$ for some positive integer $h$ if and only if $2n^2 = k(k+1)$ for some natural
number $k$, that is, $n^2$ is a triangular number; $\alpha(n, 2, h) = 0$ for some positive integer
$h$ if and only if $n = F_{2k}$ for some $k \ge 1$; and if $n = F_{2k}$ with $k \ge 1$, then every
positive integer $h$ with $\alpha(n, 2, h) = 0$ equals $F_{2k-1} + 1$.

By the factor theorem, $\alpha(n, s, h) = 0$ says that $a - h$ divides $\alpha(n, s, a)$ as a
polynomial in $a$. The case $n = 0$ is excluded: $\alpha(0, 2, a)$ has the root $2$.

Source: Seon-Hong Kim and Kenneth B. Stolarsky, *Translations and Extensions of the Nicomachean
Identity*, Journal of Integer Sequences 27 (2024), Article 24.6.3, Proposition 9
(`jis-2024-24.6.3-prop-9`). -/
public theorem nicomacheanAlpha_posIntRoot_iff {n : ℕ} (hn : 1 ≤ n) :
    ((∃ h : ℕ, 0 < h ∧ nicomacheanAlpha n 1 h = 0) ↔ ∃ k : ℕ, 2 * n ^ 2 = k * (k + 1)) ∧
      ((∃ h : ℕ, 0 < h ∧ nicomacheanAlpha n 2 h = 0) ↔ ∃ k : ℕ, 1 ≤ k ∧ n = Nat.fib (2 * k)) ∧
      ∀ k h : ℕ, 1 ≤ k → n = Nat.fib (2 * k) → 0 < h → nicomacheanAlpha n 2 h = 0 →
        h = Nat.fib (2 * k - 1) + 1 := by
  refine ⟨alpha_one_exists_iff n, ?_, fun k h hk hkn hh hroot =>
    alpha_two_root_unique n hn k h hk hkn hh hroot⟩
  constructor
  · rintro ⟨h, hh, hroot⟩
    obtain ⟨m, hsq⟩ := sq_of_alpha_two_root n h hn hh hroot
    obtain ⟨k, hk1, hkn⟩ := fib_two_mul_of_sq n hn m hsq
    exact ⟨k, hk1, hkn⟩
  · rintro ⟨k, hk1, hkn⟩
    have hE : (2 * Nat.fib (2 * k - 1) + Nat.fib (2 * k)) ^ 2 = 5 * n ^ 2 + 4 := by
      rw [hkn]
      exact fib_even_sq_identity_nat k hk1
    exact alpha_two_root_of_sq n _ hn hE

end MetaMathlibExt
