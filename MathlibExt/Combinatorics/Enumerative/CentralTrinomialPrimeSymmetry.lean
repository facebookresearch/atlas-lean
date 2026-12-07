/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Reflection of central trinomial coefficients modulo an odd prime

The recurrence reflects about the middle index of the first `p` coefficients. The proof
cancels only index residues, so it also works when the discriminant is zero modulo `p`.
-/

namespace MetaMathlibExt

private theorem mirror_of_recurrence {p m : ℕ} [Fact p.Prime] (hpm : p = 2 * m + 1)
    (B D : ZMod p) (F : ℕ → ZMod p)
    (hrec : ∀ i : ℕ, ((i + 2 : ℕ) : ZMod p) * F (i + 2) =
      B * ((2 * i + 3 : ℕ) : ZMod p) * F (i + 1) -
        D * ((i + 1 : ℕ) : ZMod p) * F i) :
    ∀ j : ℕ, j ≤ m → F (m + j) = D ^ j * F (m - j) := by
  have opposite (u v q : ℕ) (h : u + v = q * p) : (u : ZMod p) = -(v : ZMod p) := by
    have hc := congrArg (fun i : ℕ => (i : ZMod p)) h
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero] at hc
    linear_combination hc
  have index_ne_zero (i : ℕ) (hi : 0 < i) (hip : i < p) : (i : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hip) (Nat.le_of_dvd hi ((ZMod.natCast_eq_zero_iff i p).mp h))
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases j with _ | j
    · simp
    rcases j with _ | j
    · have hc := hrec (m - 1)
      have e₂ : m - 1 + 2 = m + 1 := by omega
      have e₁ : m - 1 + 1 = m := by omega
      have ep : 2 * (m - 1) + 3 = p := by omega
      rw [e₂, e₁, ep, ZMod.natCast_self, mul_zero, zero_mul, zero_sub] at hc
      have ho := opposite (m + 1) m 1 (by omega)
      apply mul_left_cancel₀ (index_ne_zero (m + 1) (by omega) (by omega))
      rw [pow_one, ho]
      rw [ho] at hc
      linear_combination hc
    · let i := m - (j + 2)
      have h₁ : m - (j + 1) = i + 1 := by dsimp [i]; omega
      have h₂ : m - j = i + 2 := by dsimp [i]; omega
      have c₂ := opposite (m + (j + 2)) (i + 1) 1 (by dsimp [i]; omega)
      have c₁ := opposite (m + (j + 1)) (i + 2) 1 (by dsimp [i]; omega)
      have cB := opposite (2 * (m + j) + 3) (2 * i + 3) 2 (by dsimp [i]; omega)
      have high := hrec (m + j)
      change ((m + (j + 2) : ℕ) : ZMod p) * F (m + (j + 2)) =
        B * ((2 * (m + j) + 3 : ℕ) : ZMod p) * F (m + (j + 1)) -
          D * ((m + (j + 1) : ℕ) : ZMod p) * F (m + j) at high
      rw [ih (j + 1) (by omega) (by omega), ih j (by omega) (by omega), h₁, h₂,
        c₂, c₁, cB] at high
      change F (m + (j + 2)) = D ^ (j + 2) * F i
      apply mul_left_cancel₀ (index_ne_zero (m + (j + 2)) (by omega) (by omega))
      rw [c₂]
      simp only [pow_succ] at high ⊢
      linear_combination high + (D ^ j * D) * hrec i

/-- **Mirror symmetry of central trinomial coefficients modulo a prime.** Let $a, b$ be integers
and let $T_n$ be the constant term of $(a x^{-1} + b + a x)^n$. For every prime $p > 2$ and every
natural number $k \le (p - 1)/2$,
$$T_{p-1-k} \equiv (b^2 - 4a^2)^{(p-1)/2 - k} \, T_k \pmod p.$$

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Theorem 1. -/
public theorem centralTrinomial_mod_prime_symmetry
    (a b : ℤ) (p k : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hk : k ≤ (p - 1) / 2) :
    centralTrinomial a b (p - 1 - k) ≡
      (b ^ 2 - 4 * a ^ 2) ^ ((p - 1) / 2 - k) * centralTrinomial a b k
      [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (ne_of_gt hp2)
  have hp' : p = 2 * m + 1 := by omega
  have hm' : (p - 1) / 2 = m := by omega
  let F (i : ℕ) : ZMod p := centralTrinomial a b i
  let D : ZMod p := (b : ZMod p) ^ 2 - 4 * (a : ZMod p) ^ 2
  have hrec (i : ℕ) : ((i + 2 : ℕ) : ZMod p) * F (i + 2) =
      (b : ZMod p) * ((2 * i + 3 : ℕ) : ZMod p) * F (i + 1) -
        D * ((i + 1 : ℕ) : ZMod p) * F i := by
    have h := congrArg (fun x : ℤ => (x : ZMod p)) (centralTrinomial_recurrence a b i)
    push_cast at h ⊢
    exact h
  have h := mirror_of_recurrence hp' (b : ZMod p) D F hrec (m - k) (by omega)
  have hhi : m + (m - k) = p - 1 - k := by omega
  have hlo : m - (m - k) = k := by omega
  rw [hhi, hlo] at h
  rw [← ZMod.intCast_eq_intCast_iff, hm']
  push_cast
  exact h

end MetaMathlibExt
