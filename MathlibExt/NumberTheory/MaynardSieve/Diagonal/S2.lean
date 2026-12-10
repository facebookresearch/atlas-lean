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
# Diagonalisation of Maynard's `S₂`

The algebraic part of the proof of Lemma 5.2 of J. Maynard, *Small gaps between primes*
(arXiv:1311.4600): for a supported family `y`, an index `m` and a bound `|y^{(m)}| ≤ y'_max`,
the quadratic form `∑_{d, e} λ_d λ_e / ∏ᵢ φ([dᵢ, eᵢ])` over `d_m = e_m = 1`, restricted to
`(dᵢ, eⱼ) = 1` for `i ≠ j`, equals `∑_u (y_u^{(m)})² / ∏ᵢ g(uᵢ)` up to an error at most
`k² y'_max² T_g^{k-1} σ'_D σ'^{k²}`, where `T_g = ∑_{u ≤ M, (u, W) = 1} μ(u)²/g(u)`,
`σ' = ∑_{s ≤ M} μ(s)²/g(s)²` and `σ'_D` is the part of `σ'` over `s > 1` with all prime factors
above `D` (every prime `p ≤ D` divides `W`, and `W` is even).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

variable {k M W : ℕ} {y : (Fin k → ℕ) → ℝ}

/-- Diagonalisation of `S₂` (algebraic part of Maynard's Lemma 5.2, with the error term left
as explicit finite sums). -/
theorem abs_sieveS2_sub_le (hy : IsSieveSupported M W y) {D : ℕ}
    (hD : ∀ p, p.Prime → p ≤ D → p ∣ W) (h2W : 2 ∣ W) (m : Fin k) {ymax' : ℝ}
    (hymax' : ∀ r, |sieveYm M m y r| ≤ ymax') :
    |∑ d ∈ sieveBox k M with d m = 1,
        ∑ e ∈ sieveBox k M with e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
          sieveLambda M y d * sieveLambda M y e / ∏ i, ((Nat.lcm (d i) (e i)).totient : ℝ) -
      ∑ u ∈ sieveBox k M, sieveYm M m y u ^ 2 / ∏ i, sieveG (u i)| ≤
      (k : ℝ) ^ 2 * ymax' ^ 2 * sumInvGCoprime M W ^ (k - 1) * sumInvGSqTail M D *
        sumInvGSq M ^ (k ^ 2) := by
  set B := (sieveBox k M).filter fun d => d m = 1 with hB
  set a : (Fin k → ℕ) → ℝ := fun d => sieveLambda M y d / ∏ i, ((d i).totient : ℝ) with ha
  set Z : (Fin k → ℕ) → ℝ := fun r => ∑ d ∈ B with ∀ i, r i ∣ d i, a d with hZdef
  have hQ : ∑ d ∈ sieveBox k M with d m = 1,
        ∑ e ∈ sieveBox k M with e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
          sieveLambda M y d * sieveLambda M y e / ∏ i, ((Nat.lcm (d i) (e i)).totient : ℝ) =
      ∑ t ∈ pairBox k M, (∏ p, pairWeight sieveG p (t p)) * Z (rowLcm t) * Z (colLcm t) := by
    rw [← sum_sum_mul_prod_sum_divisors_gcd B (filter_subset _ _) a]
    refine sum_congr rfl fun d hd => ?_
    rw [← filter_filter, sum_filter]
    refine sum_congr rfl fun e he => ?_
    by_cases hl : sieveLambda M y d * sieveLambda M y e = 0
    · have : a d * a e = 0 := by
        simp only [ha, div_mul_div_comm, hl, zero_div]
      rw [this, zero_mul, hl, zero_div, ite_self]
    obtain ⟨hdbox, hdsq, -, -⟩ := sieveLambda_support hy (left_ne_zero_of_mul hl)
    obtain ⟨hebox, hesq, -, -⟩ := sieveLambda_support hy (right_ne_zero_of_mul hl)
    have hdi : ∀ i, Squarefree (d i) := squarefree_of_squarefree_prod hdsq
    have hei : ∀ i, Squarefree (e i) := squarefree_of_squarefree_prod hesq
    rw [prod_sum_divisors_gcd_pairWeight _ d e (fun i => ((Nat.gcd (d i) (e i)).totient : ℝ))
      fun i => sum_divisors_sieveG ((hdi i).squarefree_of_dvd (Nat.gcd_dvd_left _ _))]
    by_cases hc : ∀ i j, i ≠ j → Nat.Coprime (d i) (e j)
    · rw [ite_eq_left hc, ite_eq_left hc, mul_one]
      have hd0 : ∀ i, ((d i).totient : ℝ) ≠ 0 := fun i =>
        (Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (hdi i).ne_zero))).ne'
      have he0 : ∀ i, ((e i).totient : ℝ) ≠ 0 := fun i =>
        (Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (hei i).ne_zero))).ne'
      have hg0 : ∀ i, ((Nat.gcd (d i) (e i)).totient : ℝ) ≠ 0 := fun i =>
        (Nat.cast_pos.2 (Nat.totient_pos.2
          (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (hdi i).ne_zero)))).ne'
      have hl' : ∀ i, ((Nat.lcm (d i) (e i)).totient : ℝ) =
          ((d i).totient : ℝ) * (e i).totient / ((Nat.gcd (d i) (e i)).totient : ℝ) := fun i => by
        rw [eq_div_iff (hg0 i)]
        exact_mod_cast totient_lcm_mul_totient_gcd (hdi i) (hei i)
      simp_rw [hl']
      rw [prod_div_distrib, prod_mul_distrib, ha]
      have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => hd0 i
      have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => he0 i
      have := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => hg0 i
      field_simp
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero, mul_zero]
  have hgpos : ∀ n, n ≠ 0 → Nat.Coprime n W → 0 < sieveG n := fun n _ hn =>
    sieveG_pos fun h2 => by
      have := Nat.Coprime.coprime_dvd_left h2 hn
      exact absurd (Nat.Coprime.eq_one_of_dvd this h2W) (by norm_num)
  have hZ : ∀ r, Z r = sieveYm M m y r *
      ∏ i, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / sieveG (r i) := by
    intro r
    have hZS : Z r = ∑ d ∈ sieveBox k M with (∀ i, r i ∣ d i) ∧ d m = 1,
        sieveLambda M y d / ∏ i, ((d i).totient : ℝ) := by
      simp only [hZdef, hB, filter_filter]
      exact sum_congr (by ext d; simp [and_comm]) fun _ _ => rfl
    by_cases hS : Z r = 0
    · have : sieveYm M m y r = 0 := by rw [sieveYm, ← hZS, hS, mul_zero]
      rw [hS, this, zero_mul]
    obtain ⟨hrbox, hrsq, hrcop, -, -⟩ := sieveYm_sum_support hy (hZS ▸ hS)
    rw [sieveYm, ← hZS, mul_comm (∏ i, _ * _) (Z r), mul_assoc, ← prod_mul_distrib]
    rw [prod_eq_one fun i _ => ?_, mul_one]
    have hpos := hgpos (r i) (by have := (mem_sieveBox.1 hrbox i).1; omega)
      (coprime_of_coprime_prod hrcop i)
    have hmu := moebius_sq_real_of_squarefree (squarefree_of_squarefree_prod hrsq i)
    field_simp
    linear_combination hmu
  have := abs_sum_quadratic_sub_le (D := D) (h := sieveG) (Y := sieveYm M m y) (Z := Z)
    (I := {m}) sieveG_nonneg sieveG_one (fun a b hab => sieveG_mul hab) hgpos hD
    (fun r hr => by
      obtain ⟨h1, h2, h3, -, h5⟩ := sieveYm_support hy hr
      exact ⟨h1, h2, h3, fun i hi => by rw [mem_singleton.1 hi]; exact h5⟩)
    hZ hymax'
  rw [card_singleton] at this
  rw [hQ]
  exact this

end MathlibExt.NumberTheory.MaynardSieve
