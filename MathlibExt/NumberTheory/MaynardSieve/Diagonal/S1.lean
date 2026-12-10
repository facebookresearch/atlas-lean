/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Defs
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Arith
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Basic
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Quadratic
import Mathlib.Tactic

/-!
# Diagonalisation of Maynard's `S₁`

The algebraic part of the proof of Lemma 5.1 of J. Maynard, *Small gaps between primes*
(arXiv:1311.4600): for a supported family `y` with `|y| ≤ y_max`, the quadratic form
`∑_{d, e} λ_d λ_e / ∏ᵢ [dᵢ, eᵢ]`, restricted to `(dᵢ, eⱼ) = 1` for `i ≠ j`, equals
`∑_u y_u² / ∏ᵢ φ(uᵢ)` up to an error at most
`k² y_max² T^k σ_D σ^{k²}`, where `T = ∑_{u ≤ M, (u, W) = 1} μ(u)²/φ(u)`,
`σ = ∑_{s ≤ M} μ(s)²/φ(s)²` and `σ_D` is the part of `σ` over `s > 1` with all prime factors
above `D` (every prime `p ≤ D` divides `W`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

variable {k M W : ℕ} {y : (Fin k → ℕ) → ℝ}

/-- Diagonalisation of `S₁` (algebraic part of Maynard's Lemma 5.1, with the error term of
(5.11)–(5.12) left as explicit finite sums). -/
theorem abs_sieveS1_sub_le (hy : IsSieveSupported M W y) {D : ℕ}
    (hD : ∀ p, p.Prime → p ≤ D → p ∣ W) {ymax : ℝ} (hymax : ∀ r, |y r| ≤ ymax) :
    |∑ d ∈ sieveBox k M, ∑ e ∈ sieveBox k M with ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
        sieveLambda M y d * sieveLambda M y e / ∏ i, (Nat.lcm (d i) (e i) : ℝ) -
      ∑ u ∈ sieveBox k M, y u ^ 2 / ∏ i, ((u i).totient : ℝ)| ≤
      (k : ℝ) ^ 2 * ymax ^ 2 * sumInvTotientCoprime M W ^ k * sumInvTotientSqTail M D *
        sumInvTotientSq M ^ (k ^ 2) := by
  set a : (Fin k → ℕ) → ℝ := fun d => sieveLambda M y d / ∏ i, (d i : ℝ) with ha
  set Z : (Fin k → ℕ) → ℝ := fun r => ∑ d ∈ sieveBox k M with ∀ i, r i ∣ d i, a d with hZdef
  have hQ : ∑ d ∈ sieveBox k M, ∑ e ∈ sieveBox k M with ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
        sieveLambda M y d * sieveLambda M y e / ∏ i, (Nat.lcm (d i) (e i) : ℝ) =
      ∑ t ∈ pairBox k M, (∏ p, pairWeight (fun n => (n.totient : ℝ)) p (t p)) *
        Z (rowLcm t) * Z (colLcm t) := by
    rw [← sum_sum_mul_prod_sum_divisors_gcd (sieveBox k M) subset_rfl a]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_filter]
    refine sum_congr rfl fun e he => ?_
    rw [prod_sum_divisors_gcd_pairWeight _ d e (fun i => (Nat.gcd (d i) (e i) : ℝ))
      fun i => by exact_mod_cast Nat.sum_totient _]
    by_cases hc : ∀ i j, i ≠ j → Nat.Coprime (d i) (e j)
    · rw [ite_eq_left hc, ite_eq_left hc, mul_one]
      have hd0 : ∀ i, (d i : ℝ) ≠ 0 := fun i => by
        have := (mem_sieveBox.1 hd i).1; exact_mod_cast (show d i ≠ 0 by omega)
      have he0 : ∀ i, (e i : ℝ) ≠ 0 := fun i => by
        have := (mem_sieveBox.1 he i).1; exact_mod_cast (show e i ≠ 0 by omega)
      have hg0 : ∀ i, (Nat.gcd (d i) (e i) : ℝ) ≠ 0 := fun i => by
        have := (mem_sieveBox.1 hd i).1
        exact_mod_cast Nat.gcd_ne_zero_left (show d i ≠ 0 by omega)
      have hl : ∀ i, (Nat.lcm (d i) (e i) : ℝ) =
          (d i : ℝ) * e i / (Nat.gcd (d i) (e i) : ℝ) := fun i => by
        rw [eq_div_iff (hg0 i), mul_comm]
        exact_mod_cast Nat.gcd_mul_lcm (d i) (e i)
      simp_rw [hl]
      rw [prod_div_distrib, prod_mul_distrib, ha]
      have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => hd0 i
      have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => he0 i
      have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => hg0 i
      field_simp
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
  have := abs_sum_quadratic_sub_le (D := D) (h := fun n => (n.totient : ℝ)) (Y := y) (Z := Z)
    (I := ∅) (fun n => Nat.cast_nonneg _) (by simp)
    (fun a b hab => by simp only [Nat.totient_mul hab, Nat.cast_mul])
    (fun n hn _ => (Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)))) hD
    (fun r hr => by
      obtain ⟨h1, h2, h3, -⟩ := hy r hr
      exact ⟨h1, h2, h3, fun i hi => absurd hi (Finset.notMem_empty i)⟩)
    (fun r => sum_sieveLambda_div_prod hy r) hymax
  rw [card_empty, Nat.sub_zero] at this
  rw [hQ]
  exact this

end MathlibExt.NumberTheory.MaynardSieve
