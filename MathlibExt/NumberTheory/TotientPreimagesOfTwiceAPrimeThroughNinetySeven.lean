/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Totient preimages of twice a prime through ninety-seven -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def good : List ℕ :=
  [5, 11, 23, 29, 41, 53, 83, 89]

private theorem powers :
    ∀ p : Fin 98,
      5 ≤ p.val →
        p.val.Prime →
          ∀ q : Fin 196,
            q.val.Prime →
              ∀ e : Fin 9,
                0 < e.val →
                  q.val ^ (e.val - 1) * (q.val - 1) ∣ 2 * p.val →
                    q.val ^ e.val ∣ 12 * (2 * p.val + 1) :=
  by decide +kernel

private theorem bound (p n : ℕ) (hp : 5 ≤ p) (hh : p ≤ 97) (pr : p.Prime)
    (h : n.totient = 2 * p) : n ∣ 12 * (2 * p + 1) := by
  have nz : n ≠ 0 := by intro hn; subst n; simp at h; omega
  have bp : 0 < 2 * p := by omega
  apply (Nat.factorization_le_iff_dvd nz (by positivity)).mp; intro q
  by_cases z : n.factorization q = 0
  · simp [z]
  · have qpr : q.Prime := by
      by_contra hq
      exact z (Nat.factorization_eq_zero_of_not_prime n hq)
    have qpn : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
    have ez : 0 < n.factorization q := by omega
    have dv := Nat.totient_dvd_of_dvd qpn; rw [Nat.totient_prime_pow qpr ez, h] at dv
    have small := Nat.le_of_dvd bp dv
    have q2 := qpr.two_le; have basePos : 0 < q ^ (n.factorization q - 1) := by positivity
    have qlt : q < 196 := by
      nlinarith [Nat.sub_add_cancel (show 1 ≤ q by omega),
        Nat.le_mul_of_pos_left (q - 1) basePos]
    have el : n.factorization q < 9 := by
      by_contra! he; have w : (2 : ℕ) ^ 8 ≤ q ^ 8 := Nat.pow_le_pow_left q2 8
      have v : q ^ 8 ≤ q ^ (n.factorization q - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have u :=
        Nat.le_mul_of_pos_right (q ^ (n.factorization q - 1)) (show 0 < q - 1 by omega);
      norm_num at w; omega
    exact
      (qpr.pow_dvd_iff_le_factorization (by positivity)).mp
        (powers ⟨p, by omega⟩ hp pr ⟨q, qlt⟩ qpr ⟨_, el⟩ ez dv)

private theorem eligible :
    ∀ p : Fin 98, 5 ≤ p.val → p.val.Prime → ((2 * p.val + 1).Prime ↔ p.val ∈ good) := by
  decide +kernel

private theorem trials :
    ∀ p : Fin 98,
      5 ≤ p.val →
        p.val.Prime →
          ∀ n ∈ (12 * (2 * p.val + 1)).divisors,
            n.totient = 2 * p.val ↔
              p.val ∈ good ∧ (n = 2 * p.val + 1 ∨ n = 2 * (2 * p.val + 1)) :=
  by decide +kernel

private theorem allInputs (p n : ℕ) (l : 5 ≤ p) (u : p ≤ 97) (pr : p.Prime) :
    (n.totient = 2 * p → n ∣ 12 * (2 * p + 1) ∧ n ≤ 12 * (2 * p + 1)) ∧
      (n.totient = 2 * p ↔ p ∈ good ∧ (n = 2 * p + 1 ∨ n = 2 * (2 * p + 1))) := by
  have pos : 0 < 12 * (2 * p + 1) := by positivity
  have step (a : ℕ) (ha : a ∣ 12 * (2 * p + 1)) :=
    trials ⟨p, by omega⟩ l pr a (Nat.mem_divisors.mpr ⟨ha, pos.ne'⟩)
  constructor
  · intro h; have b := bound p n l u pr h; exact ⟨b, Nat.le_of_dvd pos b⟩
  · constructor
    · intro h; exact (step _ (bound p n l u pr h)).mp h
    · rintro ⟨mem, e | e⟩ <;> subst n
      · exact (step _ (dvd_mul_left _ _)).mpr ⟨mem, Or.inl rfl⟩
      · have dv : 2 * (2 * p + 1) ∣ 12 * (2 * p + 1) := by use 6; ring
        exact (step _ dv).mpr ⟨mem, Or.inr rfl⟩

/-- **Totient preimages of twice a prime through ninety-seven**

For each prime $5\le p\le97$, the full positive-integer fiber of $2p$ under Euler's
function is $\{2p+1,2(2p+1)\}$ if $p\in\{5,11,23,29,41,53,83,89\}$ and empty otherwise.
There is no cutoff on the preimage $n$. Indeed, $\varphi(n)=2p$ forces each prime-power
factor $q^e$ of $n$ to satisfy $q^{e-1}(q-1)\mid2p$. The possible factors force
$n\mid12(2p+1)$ and therefore $n\le12(2p+1)$ before any divisor search is made.

Source: Carl Pomerance, [Euler’s φ function](https://math.dartmouth.edu/~carlp/PDF/phitalk2.pdf#page=16),
numbered slides 4, 15–16 and 19. The classification in the stated prime range is derived here. -/
public theorem totient_preimages_of_twice_a_prime_through_ninety_seven :
    let good : List ℕ := [5, 11, 23, 29, 41, 53, 83, 89]
    (∀ p : Fin 98, 5 ≤ p.val → p.val.Prime → ((2 * p.val + 1).Prime ↔ p.val ∈ good)) ∧
      ∀ p n : ℕ,
        5 ≤ p →
          p ≤ 97 →
            p.Prime →
              (n.totient = 2 * p → n ∣ 12 * (2 * p + 1) ∧ n ≤ 12 * (2 * p + 1)) ∧
                (n.totient = 2 * p ↔ p ∈ good ∧ (n = 2 * p + 1 ∨ n = 2 * (2 * p + 1))) := by
  intro good
  exact ⟨eligible, allInputs⟩

end MetaMathlibExt
