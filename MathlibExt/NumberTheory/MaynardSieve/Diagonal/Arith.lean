/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# Arithmetic lemmas for Maynard's diagonalisation

Elementary identities used in Section 5 of J. Maynard, *Small gaps between primes*
(arXiv:1311.4600): factors of squarefree products, multiplicativity of
`sieveG n = ∏_{p ∣ n} (p - 2)` over coprime factors, the identities `φ(n) = ∏_{p ∣ n} (p - 1)` and
`∑_{u ∣ n} sieveG(u) = φ(n)` for squarefree `n`, `φ([a, b]) φ((a, b)) = φ(a) φ(b)` for squarefree
`a, b`, and the factorisation of sums over the box `sieveBox k M` into products of one-variable
sums.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

/-- **Factors of a squarefree product are coprime.** If `∏ᵢ dᵢ` is squarefree, then `dᵢ` and `dⱼ`
are coprime for `i ≠ j`.

Source: derived here. -/
theorem coprime_apply_of_squarefree_prod {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : Squarefree (∏ i, d i)) {i j : ι} (hij : i ≠ j) : Nat.Coprime (d i) (d j) := by
  classical
  have hdvd : d i * d j ∣ ∏ l, d l := by
    rw [← Finset.prod_pair hij]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  exact Nat.coprime_of_squarefree_mul (hd.squarefree_of_dvd hdvd)

/-- Each factor `rᵢ` of a squarefree product `∏ᵢ rᵢ` is squarefree.

Source: derived here. -/
theorem squarefree_of_squarefree_prod {k : ℕ} {r : Fin k → ℕ} (h : Squarefree (∏ i, r i))
    (i : Fin k) : Squarefree (r i) :=
  h.squarefree_of_dvd (Finset.dvd_prod_of_mem r (mem_univ i))

/-- `sieveG (a * b) = sieveG a * sieveG b` for coprime `a` and `b`.

Source: derived here. -/
theorem sieveG_mul {a b : ℕ} (h : Nat.Coprime a b) : sieveG (a * b) = sieveG a * sieveG b := by
  unfold sieveG
  rw [Nat.Coprime.primeFactors_mul h, prod_union h.disjoint_primeFactors]

/-- `sieveG 1 = 1`.

Source: derived here. -/
theorem sieveG_one : sieveG 1 = 1 := by simp [sieveG]

/-- `sieveG n ≥ 0`.

Source: derived here. -/
theorem sieveG_nonneg (n : ℕ) : 0 ≤ sieveG n := by
  unfold sieveG
  refine prod_nonneg fun p hp => ?_
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  have : (2 : ℝ) ≤ p := by exact_mod_cast this
  linarith

/-- `sieveG n > 0` when `2 ∤ n` (every prime factor is then at least `3`).

Source: derived here. -/
theorem sieveG_pos {n : ℕ} (h : ¬ 2 ∣ n) : 0 < sieveG n := by
  unfold sieveG
  refine prod_pos fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have h2 : p ≠ 2 := by
    rintro rfl
    exact h (Nat.dvd_of_mem_primeFactors hp)
  have : 3 ≤ p := by have := hp'.two_le; omega
  have : (3 : ℝ) ≤ p := by exact_mod_cast this
  linarith

/-- `φ` as a real-valued multiplicative arithmetic function. -/
private noncomputable def totientAF : ArithmeticFunction ℝ :=
  ⟨fun n => (n.totient : ℝ), by simp⟩

private theorem totientAF_apply (n : ℕ) : totientAF n = (n.totient : ℝ) := rfl

private theorem isMultiplicative_totientAF : totientAF.IsMultiplicative := by
  refine ⟨by simp [totientAF_apply], fun {m n} h => ?_⟩
  simp only [totientAF_apply, Nat.totient_mul h, Nat.cast_mul]

/-- For squarefree `n`, `φ(n) = ∏_{p ∣ n} (p - 1)`, as real numbers.

Source: derived here. -/
theorem totient_eq_prod_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
  rw [← totientAF_apply, ← Nat.prod_primeFactors_of_squarefree hn,
    isMultiplicative_totientAF.map_prod_of_prime _ fun p hp => Nat.prime_of_mem_primeFactors hp,
    Nat.prod_primeFactors_of_squarefree hn]
  refine prod_congr rfl fun p hp => ?_
  rw [totientAF_apply, Nat.totient_prime (Nat.prime_of_mem_primeFactors hp),
    Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

/-- `∑_{u ∣ n} sieveG(u) = φ(n)` for squarefree `n`, as real numbers.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), proof of Lemma 5.2: together with `totient_lcm_mul_totient_gcd` this gives
(5.21); the proof is derived here. -/
theorem sum_divisors_sieveG {n : ℕ} (hn : Squarefree n) :
    ∑ u ∈ n.divisors, sieveG u = (n.totient : ℝ) := by
  have hm := ArithmeticFunction.IsMultiplicative.prodPrimeFactors (fun p : ℕ => (p : ℝ) - 2)
  have := hm.prodPrimeFactors_one_add_of_squarefree hn
  rw [totient_eq_prod_of_squarefree hn]
  have e1 : ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) =
      ∏ p ∈ n.primeFactors, (1 + ArithmeticFunction.prodPrimeFactors
        (fun p : ℕ => (p : ℝ) - 2) p) := by
    refine prod_congr rfl fun p hp => ?_
    have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [ArithmeticFunction.prodPrimeFactors_apply hp0,
      Nat.Prime.primeFactors (Nat.prime_of_mem_primeFactors hp)]
    simp; ring
  rw [e1, this]
  refine sum_congr rfl fun d hd => ?_
  rw [ArithmeticFunction.prodPrimeFactors_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  rfl

/-- For `r ∣ a` with `a ≠ 0`, `∑_{d ∣ a, r ∣ d} F(d) = ∑_{e ∣ a / r} F(r e)`.

Source: derived here. -/
theorem sum_divisors_filter_dvd {β : Type*} [AddCommMonoid β] {r a : ℕ} (hr : r ∣ a)
    (ha : a ≠ 0) (F : ℕ → β) :
    ∑ d ∈ a.divisors with r ∣ d, F d = ∑ e ∈ (a / r).divisors, F (r * e) := by
  have hr0 : r ≠ 0 := by rintro rfl; exact ha (zero_dvd_iff.1 hr)
  have himg : (a.divisors.filter (r ∣ ·)) = (a / r).divisors.image (r * ·) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hda, -⟩, e, rfl⟩
      refine ⟨e, ⟨?_, ?_⟩, rfl⟩
      · exact Nat.dvd_div_of_mul_dvd hda
      · intro h0
        rw [Nat.div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · exact hr0 h0
        · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hr) (by omega)
    · rintro ⟨e, ⟨he, -⟩, rfl⟩
      refine ⟨⟨?_, ha⟩, dvd_mul_right _ _⟩
      obtain ⟨c, hc⟩ := he
      refine ⟨c, ?_⟩
      rw [mul_assoc, ← hc, Nat.mul_div_cancel' hr]
  rw [Finset.filter_congr_decidable, himg, sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0) h

/-- Filtering the box by a coordinatewise condition gives a box of filtered intervals. -/
private theorem filter_sieveBox_eq {k M : ℕ} (P : Fin k → ℕ → Prop) [∀ i, DecidablePred (P i)] :
    (sieveBox k M).filter (fun r => ∀ i, P i (r i)) =
      Fintype.piFinset fun i => (Icc 1 M).filter (P i) := by
  ext r
  simp [sieveBox, Fintype.mem_piFinset, forall_and]

/-- A sum of a product over a coordinatewise-filtered box factorises:
`∑_{r ∈ sieveBox k M, P i (rᵢ) ∀ i} ∏ᵢ fᵢ(rᵢ) = ∏ᵢ ∑_{x ∈ [1, M], P i x} fᵢ(x)`.

Source: derived here. -/
theorem sum_filter_sieveBox_prod {k M : ℕ} (P : Fin k → ℕ → Prop) [∀ i, DecidablePred (P i)]
    (f : Fin k → ℕ → ℝ) :
    ∑ r ∈ (sieveBox k M).filter (fun r => ∀ i, P i (r i)), ∏ i, f i (r i) =
      ∏ i, ∑ x ∈ (Icc 1 M).filter (P i), f i x := by
  rw [filter_sieveBox_eq, Finset.prod_univ_sum]

/-- `φ([a, b]) φ((a, b)) = φ(a) φ(b)` for squarefree `a, b`.

Source: derived here; with `sum_divisors_sieveG` it gives (5.21) of J. Maynard, *Small gaps between
primes*, Ann. of Math. 181 (2015) 383–413 (arXiv:1311.4600v3). -/
theorem totient_lcm_mul_totient_gcd {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    (a.lcm b).totient * (a.gcd b).totient = a.totient * b.totient := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha0)
  set g := a.gcd b with hgdef
  set a' := a / g
  set b' := b / g
  have ha' : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb' : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hab' : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg
  have hga' : Nat.Coprime g a' := Nat.coprime_of_squarefree_mul (ha' ▸ ha)
  have hgb' : Nat.Coprime g b' := Nat.coprime_of_squarefree_mul (hb' ▸ hb)
  have hl : a.lcm b = g * (a' * b') := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm]
    conv_lhs => rw [ha', hb']
    ring
  rw [hl, Nat.totient_mul (Nat.Coprime.mul_right hga' hgb'), Nat.totient_mul hab']
  conv_rhs => rw [ha', hb', Nat.totient_mul hga', Nat.totient_mul hgb']
  ring

end MathlibExt.NumberTheory.MaynardSieve
