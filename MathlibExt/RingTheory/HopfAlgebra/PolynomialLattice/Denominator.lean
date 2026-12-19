/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Recovery
import Mathlib.Tactic

/-!
# Reconstructing integral denominator sequences from their prime-power choices
-/

public section
open Finset
namespace PolynomialLattice

structure Admissible (d : ℕ → ℕ) : Prop where
  pos : ∀ n, 0 < d n
  zero : d 0 = 1
  one : d 1 = 1
  product : ∀ i j, d i * d j ∣ d (i + j)
  coproduct : ∀ i j, d (i + j) ∣ (i + j).choose i * (d i * d j)

variable (s : Nat.Primes → ℕ → Bool)

@[expose]
def bit (p : ℕ) : ℕ → Bool := if h : p.Prime then s ⟨p,h⟩ else fun _ => false

@[expose]
def denominator (n : ℕ) := ∏ p ∈ n.factorial.primeFactors, p ^ mass p (bit s p) n

lemma denom_pos (n : ℕ) : 0 < denominator s n :=
  prod_pos fun _ h => pow_pos (Nat.prime_of_mem_primeFactors h).pos _

lemma valuation {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (denominator s n).factorization p = mass p (s ⟨p,hp⟩) n := by
  unfold denominator; rw [Nat.factorization_prod_apply (fun q h =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero)]
  rw [sum_eq_single p]
  · rw [hp.factorization_pow, Finsupp.single_eq_same]; simp [bit, hp]
  · intro q hq h; rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow,
      Finsupp.single_eq_of_ne h.symm]
  · intro h; have hz : n.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp h
    have e := mass_compl hp (s ⟨p,hp⟩) n; rw [hz] at e
    rw [hp.factorization_pow, Finsupp.single_eq_same]
    simp [bit, hp, show mass p (s ⟨p,hp⟩) n = 0 by omega]

private lemma factor_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha.ne' hb.ne']; rfl

lemma mass_bounds {p : ℕ} (hp : p.Prime) (f : ℕ → Bool) (i j : ℕ) :
    mass p f i + mass p f j ≤ mass p f (i + j) ∧ mass p f (i + j) ≤
      mass p f i + mass p f j + ((i + j).choose i).factorization p := by
  rw [mass_add hp, ← count_carries hp]; exact ⟨by omega, Nat.add_le_add_left (card_filter_le ..) _⟩

/-- **Each independent prime-power selection gives integral product and coproduct coefficients.**
Normalize $d_0=d_1=1$ and form $d_n$ by assigning it the selected Legendre sum at each prime.
All denominators are positive and satisfy
$d_i d_j\mid d_{i+j}\mid\binom{i+j}{i}d_i d_j$ for every $i,j$.

Source: Derived here for the classification posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. -/
lemma admissible : Admissible (denominator s) where
  pos := denom_pos s
  zero := by simp [denominator]
  one := by simp [denominator]
  product i j := (Nat.factorization_prime_le_iff_dvd (mul_pos (denom_pos s i) (denom_pos s j)).ne'
      (denom_pos s _).ne').mp fun p hp => by
    rw [factor_mul (denom_pos ..) (denom_pos ..)]; simp only [valuation s hp]
    exact (mass_bounds hp _ i j).1
  coproduct i j := by
    have hc : 0 < (i + j).choose i := Nat.choose_pos (by omega)
    apply (Nat.factorization_prime_le_iff_dvd (denom_pos s _).ne'
      (mul_pos hc (mul_pos (denom_pos s _) (denom_pos s _))).ne').mp
    intro p hp; rw [factor_mul hc (mul_pos (denom_pos ..) (denom_pos ..)),
      factor_mul (denom_pos ..) (denom_pos ..)]; simp only [valuation s hp]
    have := (mass_bounds hp (s ⟨p,hp⟩) i j).2; omega

lemma bounds {d : ℕ → ℕ} (h : Admissible d) {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    (d i).factorization p + (d j).factorization p ≤ (d (i + j)).factorization p ∧
    (d (i + j)).factorization p ≤ (d i).factorization p + (d j).factorization p +
      ((i + j).choose i).factorization p := by
  have hc : 0 < (i + j).choose i := Nat.choose_pos (by omega)
  have a := (Nat.factorization_prime_le_iff_dvd (mul_pos (h.pos i) (h.pos j)).ne'
    (h.pos _).ne').mpr (h.product i j) p hp
  have b := (Nat.factorization_prime_le_iff_dvd (h.pos _).ne'
    (mul_pos hc (mul_pos (h.pos _) (h.pos _))).ne').mpr (h.coproduct i j) p hp
  rw [factor_mul (h.pos i) (h.pos j)] at a
  rw [factor_mul hc (mul_pos (h.pos _) (h.pos _)), factor_mul (h.pos i) (h.pos j)] at b
  omega

end PolynomialLattice
