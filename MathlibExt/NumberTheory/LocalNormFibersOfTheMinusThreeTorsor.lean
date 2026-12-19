/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Local norm fibers of the torsor with target minus three
-/

namespace MinusThreeNorm
open Finset
private def count (m : ℕ) :=
  (((range m) ×ˢ (range m)).filter fun z => (z.1 ^ 2 + 2 * z.2 ^ 2 + 3) % m = 0).card

private lemma vanish {m n : ℕ} (d : m ∣ n) (h : count m = 0) : count n = 0 := by
  apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro ⟨x, y⟩ e
  have hn := (mem_filter.mp e).2; have hd := d.trans (Nat.dvd_of_mod_eq_zero hn)
  have :
    (x % m, y % m) ∈
      (((range m) ×ˢ (range m)).filter fun z => (z.1 ^ 2 + 2 * z.2 ^ 2 + 3) % m = 0) := by
    have mp : 0 < m := by
      by_contra! no
      obtain rfl : m = 0 := by omega
      simp at hd
    refine
      mem_filter.mpr
        ⟨mem_product.mpr
            ⟨mem_range.mpr (Nat.mod_lt _ mp), mem_range.mpr (Nat.mod_lt _ mp)⟩,
          ?_⟩
    have v : x % m ≡ x [MOD m] := Nat.mod_modEq ..
    have u : y % m ≡ y [MOD m] := Nat.mod_modEq ..
    exact
      ((v.pow 2).add ((u.pow 2).mul_left 2) |>.add_right 3).trans
        (Nat.modEq_zero_iff_dvd.mpr hd)
  exact (notMem_empty _ (card_eq_zero.mp h ▸ this))

private lemma two (k : ℕ) (hk : 0 < k) :
    count (2 ^ k) = if k = 1 then 2 else if k = 2 then 4 else 0 := by
  split_ifs with h e
  · subst k; decide
  · subst k; decide
  · exact vanish (Nat.pow_dvd_pow 2 (show 3 ≤ k by omega)) (by decide : count 8 = 0)

private def threeRegular (m : ℕ) : Finset (ℕ × ℕ) :=
  (((range m) ×ˢ (range m)).filter fun z =>
    (z.1 ^ 2 + 2 * z.2 ^ 2 + 3) % m = 0 ∧ (z.1 % 3 ≠ 0 ∨ z.2 % 3 ≠ 0))

private lemma allReg {m : ℕ} (d : 9 ∣ m) : count m = (threeRegular m).card := by
  unfold count threeRegular; congr 1; ext ⟨x, y⟩; simp only [mem_filter]; constructor
  · rintro ⟨h, z⟩; refine ⟨h, z, ?_⟩; by_contra! e
    have a := d.trans (Nat.dvd_of_mod_eq_zero z)
    obtain ⟨i, hi⟩ := Nat.dvd_of_mod_eq_zero e.1
    obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero e.2; obtain ⟨l, hl⟩ := a
    have : 9 * (i ^ 2 + 2 * j ^ 2) + 3 = 9 * l := by rw [hi, hj] at hl; nlinarith
    omega
  · exact fun h => ⟨h.1, h.2.1⟩

private lemma three
    (lift :
      ∀ k : ℕ,
        0 < k → (threeRegular (3 ^ (k + 1))).card = 3 * (threeRegular (3 ^ k)).card)
    (k : ℕ) (hk : 0 < k) : count (3 ^ k) = if k = 1 then 5 else 4 * 3 ^ (k - 1) := by
  have a (n : ℕ) : (threeRegular (3 ^ (n + 1))).card = 4 * 3 ^ n := by
    induction n with
    | zero => decide
    | succ n ih => rw [lift _ (by omega), ih, pow_succ]; ring
  split_ifs with e
  · subst k; decide
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [allReg (Nat.pow_dvd_pow 3 (show 2 ≤ n + 1 by omega))]; exact a n

private def reg (p m : ℕ) : Finset (ℕ × ℕ) :=
  (((range m) ×ˢ (range m)).filter fun z =>
    (z.1 ^ 2 + 2 * z.2 ^ 2 + 3) % m = 0 ∧ (z.1 % p ≠ 0 ∨ z.2 % p ≠ 0))

private lemma allOdd {p m : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (d : p ∣ m) :
    count m = (reg p m).card := by
  unfold count reg; congr 1; ext ⟨x, y⟩; simp only [mem_filter]; constructor
  · rintro ⟨v, e⟩; refine ⟨v, e, ?_⟩; by_contra! z; have dx := Nat.dvd_of_mod_eq_zero z.1
    have dy := Nat.dvd_of_mod_eq_zero z.2; have a := d.trans (Nat.dvd_of_mod_eq_zero e)
    have b : p ∣ x ^ 2 + 2 * y ^ 2 :=
      dvd_add (dvd_pow dx (by decide : 2 ≠ 0))
        (dvd_mul_of_dvd_right (dvd_pow dy (by decide : 2 ≠ 0)) _)
    have c : p ∣ 3 := (Nat.dvd_add_iff_right b).mpr a
    exact h3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp c |>.resolve_left hp.ne_one)
  · exact fun h => ⟨h.1, h.2.1⟩

open Classical in
private noncomputable def b (p : ℕ) : ℕ :=
  if ∃ x : ZMod p, x ^ 2 = -2 then p - 1 else p + 1

private lemma goodOdd {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (base : count p = b p)
    (lift : ∀ k : ℕ, 0 < k → (reg p (p ^ (k + 1))).card = p * (reg p (p ^ k)).card)
    (n : ℕ) : count (p ^ (n + 1)) = b p * p ^ n := by
  induction n with
  | zero => simpa using base
  | succ n ih =>
    rw [allOdd hp h3 (dvd_pow_self p (by omega)), lift _ (by omega), ←
      allOdd hp h3 (dvd_pow_self p (by omega)), ih, pow_succ]
    ring

private lemma witness {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (base : count p = b p) :
    ∃ x y : ℕ,
      x < p ∧ y < p ∧ (x ^ 2 + 2 * y ^ 2 + 3) % p = 0 ∧ (x % p ≠ 0 ∨ y % p ≠ 0) := by
  have pos : 0 < b p := by unfold b; split_ifs <;> have := hp.two_le <;> omega
  rw [← base, allOdd hp h3 (dvd_refl p)] at pos
  obtain ⟨⟨x, y⟩, e⟩ := Finset.card_pos.mp pos; obtain ⟨v, z⟩ := mem_filter.mp e
  exact ⟨x, y, mem_range.mp (mem_product.mp v).1, mem_range.mp (mem_product.mp v).2, z⟩

private lemma obstruction :
    ∀ x y z : Fin 8,
      (x.val ^ 2 + 2 * y.val ^ 2 + 3 * z.val ^ 2) % 8 = 0 →
        (x.val % 2 = 0 ∧ y.val % 2 = 0 ∧ z.val % 2 = 0) :=
  by decide

open Classical in
/-- **The local fibers of a norm torsor.**
For $x^2+2y^2=-3$, write $N(p^k)$ for the number of ordered pairs modulo
$p^k$. For an odd prime $p\ne3$, assume the finite-field norm count is
$p-1$ when $-2$ is a square, and $p+1$ otherwise. Assume the smooth lifting
formula: each level of solutions with at least one unit coordinate contributes
$p$ times as many such solutions at the next level. Then
$N(p^k)=(p-\chi_p(-2))p^{k-1}$ at good odd primes. At three the count is
$5$ for $k=1$ and $4\cdot3^{k-1}$ for $k\ge2$. The singular origin has no
lift modulo nine. At two the counts are $2,4,0$ for $k=1,2,\ge3$.

A nonsingular residue solution at every odd prime gives a local point by
Hensel lifting. At two a local point would give a primitive triple solving
$x^2+2y^2+3z^2=0\pmod8$ after clearing denominators, but none exists.
There is no real point. With the quaternion norm criterion for splitting
and invariants $0$ and $1/2$ for the split and division cases, respectively,
the algebra $(-2,-3)$ has invariant $1/2$ exactly at two and infinity.

Source: B. Poonen, [Rational Points on Varieties](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=167),
Example 5.12.8, p. 153. The torsor comes from this example. The prime-power
counts and the local invariant calculation are derived here. -/
public theorem local_norm_fibers_of_the_minus_three_torsor :
    let T (p m : ℕ) :=
      (((range m) ×ˢ (range m)).filter fun z =>
        (z.1 ^ 2 + 2 * z.2 ^ 2 + 3) % m = 0 ∧ (z.1 % p ≠ 0 ∨ z.2 % p ≠ 0))
    let N (m : ℕ) :=
      (((range m) ×ˢ (range m)).filter fun z => (z.1 ^ 2 + 2 * z.2 ^ 2 + 3) % m = 0).card
    let B (p : ℕ) := if ∃ x : ZMod p, x ^ 2 = -2 then p - 1 else p + 1
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → N p = B p) →
      (∀ p : ℕ,
          p.Prime →
            p ≠ 2 → ∀ k : ℕ, 0 < k → (T p (p ^ (k + 1))).card = p * (T p (p ^ k)).card) →
        (∀ (p : ℕ) (hp : p.Prime),
            p ≠ 2 →
              (∃ x y : ℕ,
                  x < p ∧
                    y < p ∧ (x ^ 2 + 2 * y ^ 2 + 3) % p = 0 ∧ (x % p ≠ 0 ∨ y % p ≠ 0)) →
                (let _ : Fact p.Prime := ⟨hp⟩
                ∃ x y : ℚ_[p], x ^ 2 + 2 * y ^ 2 = -3)) →
          ((∃ x y : ℚ_[2], x ^ 2 + 2 * y ^ 2 = -3) →
              ∃ x y z : Fin 8,
                (x.val ^ 2 + 2 * y.val ^ 2 + 3 * z.val ^ 2) % 8 = 0 ∧
                  (x.val % 2 ≠ 0 ∨ y.val % 2 ≠ 0 ∨ z.val % 2 ≠ 0)) →
            (∀ (p k : ℕ),
                p.Prime →
                  0 < k →
                    N (p ^ k) =
                      if p = 2 then (if k = 1 then 2 else if k = 2 then 4 else 0)
                      else
                        if p = 3 then (if k = 1 then 5 else 4 * 3 ^ (k - 1))
                        else B p * p ^ (k - 1)) ∧
              (¬∃ x y : ℝ, x ^ 2 + 2 * y ^ 2 = -3) ∧
                (∀ (p : ℕ) (hp : p.Prime),
                    let _ : Fact p.Prime := ⟨hp⟩
                    (∃ x y : ℚ_[p], x ^ 2 + 2 * y ^ 2 = -3) ↔ p ≠ 2) ∧
                  ∀ (inv : ℕ → ℚ) (arch : ℚ),
                    (∀ (p : ℕ) (hp : p.Prime),
                        let _ : Fact p.Prime := ⟨hp⟩
                        inv p =
                          if ∃ x y : ℚ_[p], x ^ 2 + 2 * y ^ 2 = -3 then 0 else 1 / 2) →
                      (arch = if ∃ x y : ℝ, x ^ 2 + 2 * y ^ 2 = -3 then 0 else 1 / 2) →
                        arch = 1 / 2 ∧
                          ∀ (p : ℕ), p.Prime → inv p = if p = 2 then 1 / 2 else 0 := by
  classical
  intro T N B base lift hensel dyad
  have realNo : ¬∃ x y : ℝ, x ^ 2 + 2 * y ^ 2 = -3 := by
    rintro ⟨x, y, h⟩
    nlinarith [sq_nonneg x, sq_nonneg y]
  have localEq (p : ℕ) (hp : p.Prime) :
    let _ : Fact p.Prime := ⟨hp⟩
    (∃ x y : ℚ_[p], x ^ 2 + 2 * y ^ 2 = -3) ↔ p ≠ 2 := by
    constructor
    · rintro h rfl; obtain ⟨x, y, z, e, n⟩ := dyad h; have := obstruction x y z e; tauto
    · intro odd; apply hensel p hp odd; by_cases e : p = 3
      · subst p; exact ⟨1, 1, by decide⟩
      · exact witness hp e (base p hp odd e)
  refine ⟨?_, realNo, localEq, ?_⟩
  · intro p k hp hk; by_cases h : p = 2
    · subst p; rw [ite_eq_left rfl]; exact two _ hk
    · rw [ite_eq_right h]; by_cases j : p = 3
      · subst p; rw [ite_eq_left rfl]; exact three (lift 3 (by decide) (by decide)) k hk
      · rw [ite_eq_right j]; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        exact goodOdd hp j (base p hp h j) (lift p hp h) n
  · intro inv arch iv ar; rw [ite_eq_right realNo] at ar; refine ⟨ar, ?_⟩; intro p hp
    rw [iv p hp]; have e := localEq p hp; dsimp only at e; rw [e]; by_cases h : p = 2 <;> simp [h]


end MinusThreeNorm
