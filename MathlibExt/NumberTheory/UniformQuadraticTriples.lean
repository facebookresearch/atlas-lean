/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Uniformity of quadratic character triples for primes congruent to three modulo eight

## References

* B. Mittou, [*Exact Frequencies of Consecutive Quadratic Residue and Nonresidue Patterns Modulo a Prime*](https://arxiv.org/pdf/2607.11068v1#page=6),
  13 July 2026, Corollary 6, p. 6.
-/

namespace ZMod

open Finset

-- Negation and a fractional linear transformation connect all eight nonzero sign triples.
private theorem same_count (C : ℤ → ℤ → ℤ → ℕ)
    (N : ∀ a b c, C a b c ≤ C (-c) (-b) (-a))
    (R : ∀ a b c, c ≠ 0 → C a b c ≤ C c (a * c) (-(b * c))) :
    ∀ a b c, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) → C a b c = C 1 1 1 := by
  have n₁ := N 1 1 1
  have n₂ := N (-1) (-1) (-1)
  have r₁ := R 1 1 1 (by decide)
  have r₂ := R 1 1 (-1) (by decide)
  have r₃ := R (-1) (-1) 1 (by decide)
  have r₄ := R 1 (-1) 1 (by decide)
  have r₅ := R (-1) (-1) (-1) (by decide)
  have r₆ := R (-1) 1 (-1) (by decide)
  have r₇ := R (-1) 1 1 (by decide)
  have r₈ := R 1 (-1) (-1) (by decide)
  norm_num at n₁ n₂ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈
  rintro a b c (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> omega

/-- **Uniform consecutive triples of quadratic signs.** At a prime $p\equiv3\pmod8$, for any
three signs $a,b,c\in\{1,-1\}$ there are $(p-3)/8$ residue classes $x$ with quadratic character
values $a,b,c$ at $x-1,x,x+1$, respectively.

Source: B. Mittou, [*Exact Frequencies of Consecutive Quadratic Residue and Nonresidue Patterns Modulo a Prime*](https://arxiv.org/pdf/2607.11068v1#page=6),
Corollary 6, p. 6. -/
public theorem card_consecutive_quadratic_triples (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (a b c : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    let χ := quadraticChar (ZMod p)
    (univ.filter fun x : ZMod p ↦ (χ (x - 1), χ x, χ (x + 1)) = (a, b, c)).card = (p - 3) / 8 := by
  intro χ
  let F (x : ZMod p) := (χ (x - 1), χ x, χ (x + 1))
  let C (a b c : ℤ) := (univ.filter fun x ↦ F x = (a, b, c)).card
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ringChar_zmod_n]; omega
  have h₂ : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hneg : χ (-1) = -1 := by
    rw [quadraticChar_neg_one hF, card, χ₄_nat_three_mod_four (by omega)]
  have htwo : χ 2 = -1 := by
    rw [quadraticChar_two hF, card, χ₈_nat_mod_eight, hp]; decide
  have hnegχ (v : ZMod p) : χ (-v) = -χ v := by rw [← neg_one_mul v, map_mul, hneg]; ring
  have hdiv (t v : ZMod p) (hv : v ≠ 0) : χ (t / v) = χ t * χ v := by
    have hmul : χ (t / v) * χ v = χ t := by rw [← map_mul, div_mul_cancel₀ _ hv]
    rcases quadraticChar_dichotomy hv with H | H <;> change χ v = _ at H <;>
      rw [H] at hmul ⊢ <;> linarith
  have N (i j k : ℤ) : C i j k ≤ C (-k) (-j) (-i) := by
    apply card_le_card_of_injOn (fun x : ZMod p ↦ -x) _ (Equiv.neg (ZMod p)).injective.injOn
    intro x hx
    have h := (mem_filter.mp hx).2
    change (χ (x - 1), χ x, χ (x + 1)) = (i, j, k) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hi, hj, hk⟩ := h
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (χ (-x - 1), χ (-x), χ (-x + 1)) = _
    rw [show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring, hnegχ, hnegχ, hnegχ]
    rw [hi, hj, hk]
  let r (x : ZMod p) := (x - 1) / (x + 1)
  have R (i j k : ℤ) (hk₀ : k ≠ 0) : C i j k ≤ C k (i * k) (-(j * k)) := by
    apply card_le_card_of_injOn r
    · intro x hx
      have h := (mem_filter.mp hx).2
      change (χ (x - 1), χ x, χ (x + 1)) = (i, j, k) at h
      simp only [Prod.mk.injEq] at h
      have hx₀ : x + 1 ≠ 0 := fun hz ↦ hk₀ (by rw [← h.2.2, hz]; exact χ.map_zero)
      have hm : r x - 1 = -2 / (x + 1) := by dsimp [r]; field_simp; ring
      have hp' : r x + 1 = 2 * x / (x + 1) := by dsimp [r]; field_simp; ring
      apply mem_filter.mpr ⟨mem_univ _, ?_⟩
      change (χ (r x - 1), χ ((x - 1)/(x + 1)), χ (r x + 1)) = _
      rw [hm, hp', hdiv _ _ hx₀, hdiv _ _ hx₀, hdiv _ _ hx₀, hnegχ, map_mul, htwo,
        h.1, h.2.1, h.2.2]
      ring_nf
    · intro x hx y hy hr
      have nz {z : ZMod p} (hz : z ∈ univ.filter fun t ↦ F t = (i, j, k)) : z + 1 ≠ 0 := by
        intro he
        have H := congrArg (fun v : ℤ × ℤ × ℤ ↦ v.2.2) (mem_filter.mp hz).2
        change χ (z + 1) = k at H; rw [he, χ.map_zero] at H; exact hk₀ H.symm
      have he := (div_eq_div_iff (nz hx) (nz hy)).mp hr
      apply (mul_left_cancel₀ h₂ : ∀ {b c : ZMod p}, 2 * b = 2 * c → b=c)
      linear_combination he
  have hcount := same_count C N R
  let T : Finset ℤ := {1, -1}
  have H := sum_card_fiberwise_eq_card_filter (univ : Finset (ZMod p)) (T ×ˢ T ×ˢ T) F
  have hset : univ.filter (fun x ↦ F x ∈ T ×ˢ T ×ˢ T) = univ \ ({0, 1, -1} : Finset (ZMod p)) := by
    have hiff (z : ZMod p) : χ z ∈ T ↔ z ≠ 0 := by
      by_cases hz : z = 0
      · simp [hz, T, χ]
      · have h : χ z = 1 ∨ χ z = -1 := quadraticChar_dichotomy hz
        simpa [T, hz] using h
    ext x
    simp only [mem_filter, mem_univ, true_and, F, mem_product, hiff, mem_sdiff,
      mem_insert, mem_singleton, sub_ne_zero, not_or, ne_eq]
    grind [add_eq_zero_iff_eq_neg]
  rw [hset, card_sdiff_of_subset (subset_univ _)] at H
  have hnegne := Ring.neg_one_ne_one_of_char_ne_two hF
  have hcard3 : ({0, 1, -1} : Finset (ZMod p)).card = 3 := by
    simp [card_insert_of_notMem, hnegne.symm]
  rw [hcard3, card_univ, ZMod.card] at H
  simp only [sum_product] at H
  change (∑ i ∈ T, ∑ j ∈ T, ∑ k ∈ T, C i j k) = p - 3 at H
  have const (i j k : ℤ) (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) : C i j k = C 1 1 1 := by
    exact hcount _ _ _ (by simpa [T] using hi) (by simpa [T] using hj) (by simpa [T] using hk)
  have H' : 8 * C 1 1 1 = p - 3 := by
    calc
      _ = ∑ i ∈ T, ∑ j ∈ T, ∑ k ∈ T, C 1 1 1 := by simp [T]; omega
      _ = _ := Eq.trans (sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦
          sum_congr rfl fun k hk ↦ (const i j k hi hj hk).symm) H
  change C a b c = _
  rw [hcount _ _ _ ha hb hc]; omega

end ZMod
