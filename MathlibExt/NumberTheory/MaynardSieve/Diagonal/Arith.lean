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
(arXiv:1311.4600): the Möbius sum over divisors, multiplicativity of `φ` and of
`g(n) = ∏_{p ∣ n} (p - 2)` over coprime factors, the identity `∑_{u ∣ n} g(u) = φ(n)` and
`∑_{e ∣ n} μ(e) e / φ(e) = μ(n) / φ(n)` for squarefree `n`, and the factorisation of sums over
the box `sieveBox k M` into products of one-variable sums.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

/-- An `if` whose condition holds, for any decidability instance. -/
theorem ite_true_of {c : Prop} [Decidable c] (hc : c) {α : Type*} (a b : α) :
    (if c then a else b) = a := by simp [hc]

/-- An `if` whose condition fails, for any decidability instance. -/
theorem ite_false_of {c : Prop} [Decidable c] (hc : ¬c) {α : Type*} (a b : α) :
    (if c then a else b) = b := by simp [hc]

/-- `∑_{d ∣ n} μ(d) = [n = 1]`, over `ℝ`. -/
theorem sum_divisors_moebius_real (n : ℕ) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at h
  exact h

/-- Two distinct factors of a squarefree product over `Fin k` are coprime. -/
theorem coprime_of_squarefree_prod {k : ℕ} {r : Fin k → ℕ} (h : Squarefree (∏ i, r i))
    {i j : Fin k} (hij : i ≠ j) : Nat.Coprime (r i) (r j) := by
  have hdvd : r i * r j ∣ ∏ l, r l := by
    rw [← Finset.mul_prod_erase univ r (mem_univ i),
      ← Finset.mul_prod_erase (univ.erase i) r (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
    exact mul_dvd_mul_left _ (dvd_mul_right _ _)
  exact Nat.coprime_of_squarefree_mul (h.squarefree_of_dvd hdvd)

/-- Each factor of a squarefree product is squarefree. -/
theorem squarefree_of_squarefree_prod {k : ℕ} {r : Fin k → ℕ} (h : Squarefree (∏ i, r i))
    (i : Fin k) : Squarefree (r i) :=
  h.squarefree_of_dvd (Finset.dvd_prod_of_mem r (mem_univ i))

/-- Each factor of a product coprime to `W` is coprime to `W`. -/
theorem coprime_of_coprime_prod {k W : ℕ} {r : Fin k → ℕ} (h : Nat.Coprime (∏ i, r i) W)
    (i : Fin k) : Nat.Coprime (r i) W :=
  Nat.Coprime.coprime_dvd_left (Finset.dvd_prod_of_mem r (mem_univ i)) h

/-- A function multiplicative over coprime pairs is multiplicative over pairwise coprime
finite products. -/
theorem map_prod_of_coprime_mul {ι : Type*} (f : ℕ → ℝ) (h1 : f 1 = 1)
    (hmul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b) (s : Finset ι) (t : ι → ℕ)
    (hs : (s : Set ι).Pairwise (Function.onFun Nat.Coprime t)) :
    f (∏ i ∈ s, t i) = ∏ i ∈ s, f (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hs' : (s : Set ι).Pairwise (Function.onFun Nat.Coprime t) :=
      hs.mono (by simp)
    have hcop : Nat.Coprime (t a) (∏ i ∈ s, t i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      exact hs (by simp) (by simp [hi]) (by rintro rfl; exact ha hi)
    rw [hmul _ _ hcop, ih hs']

/-- Maynard's `g` is multiplicative over coprime pairs. -/
theorem sieveG_mul {a b : ℕ} (h : Nat.Coprime a b) : sieveG (a * b) = sieveG a * sieveG b := by
  unfold sieveG
  rw [Nat.Coprime.primeFactors_mul h, prod_union h.disjoint_primeFactors]

/-- `g(1) = 1`. -/
theorem sieveG_one : sieveG 1 = 1 := by simp [sieveG]

/-- `g(n) ≥ 0`. -/
theorem sieveG_nonneg (n : ℕ) : 0 ≤ sieveG n := by
  unfold sieveG
  refine prod_nonneg fun p hp => ?_
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  have : (2 : ℝ) ≤ p := by exact_mod_cast this
  linarith

/-- `g(n) > 0` when `2 ∤ n` (every prime factor is then at least `3`). -/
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

/-- For squarefree `n`, `φ(n) = ∏_{p ∣ n} (p - 1)`. -/
theorem totient_eq_prod_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
  rw [← totientAF_apply, ← Nat.prod_primeFactors_of_squarefree hn,
    isMultiplicative_totientAF.map_prod_of_prime _ fun p hp => Nat.prime_of_mem_primeFactors hp,
    Nat.prod_primeFactors_of_squarefree hn]
  refine prod_congr rfl fun p hp => ?_
  rw [totientAF_apply, Nat.totient_prime (Nat.prime_of_mem_primeFactors hp),
    Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

/-- `∑_{u ∣ n} g(u) = φ(n)` for squarefree `n` (Maynard, proof of Lemma 5.2). -/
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

/-- `μ(n) n / φ(n)` as a real-valued multiplicative arithmetic function. -/
private noncomputable def mobIdTotAF : ArithmeticFunction ℝ :=
  ⟨fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) * n / (n.totient : ℝ), by simp⟩

private theorem isMultiplicative_mobIdTotAF : mobIdTotAF.IsMultiplicative := by
  refine ⟨by simp [mobIdTotAF], fun {m n} h => ?_⟩
  simp only [mobIdTotAF, ArithmeticFunction.coe_mk,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- `μ(n) / φ(n)` as a real-valued multiplicative arithmetic function. -/
private noncomputable def mobTotAF : ArithmeticFunction ℝ :=
  ⟨fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n.totient : ℝ), by simp⟩

private theorem isMultiplicative_mobTotAF : mobTotAF.IsMultiplicative := by
  refine ⟨by simp [mobTotAF], fun {m n} h => ?_⟩
  simp only [mobTotAF, ArithmeticFunction.coe_mk,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h]
  push_cast
  rw [mul_div_mul_comm]

/-- `∑_{e ∣ n} μ(e) e / φ(e) = μ(n) / φ(n)` for squarefree `n` (Maynard, proof of
Lemma 5.3). -/
theorem sum_divisors_moebius_mul_div_totient {n : ℕ} (hn : Squarefree n) :
    ∑ e ∈ n.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) * e / (e.totient : ℝ) =
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n.totient : ℝ) := by
  have h1 := isMultiplicative_mobIdTotAF.prodPrimeFactors_one_add_of_squarefree hn
  have h2 : mobTotAF n = ∏ p ∈ n.primeFactors, mobTotAF p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
    exact isMultiplicative_mobTotAF.map_prod_of_prime _
      fun p hp => Nat.prime_of_mem_primeFactors hp
  change ∑ e ∈ n.divisors, mobIdTotAF e = mobTotAF n
  rw [← h1, h2]
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  simp only [mobIdTotAF, mobTotAF, ArithmeticFunction.coe_mk,
    ArithmeticFunction.moebius_apply_prime hp', Nat.totient_prime hp']
  have : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
  rw [Nat.cast_sub hp'.one_le, Nat.cast_one]
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Divisors of `a` that are multiples of `r` are the `r * e` with `e ∣ a / r`. -/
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
theorem filter_sieveBox_eq {k M : ℕ} (P : Fin k → ℕ → Prop) [∀ i, DecidablePred (P i)] :
    (sieveBox k M).filter (fun r => ∀ i, P i (r i)) =
      Fintype.piFinset fun i => (Icc 1 M).filter (P i) := by
  ext r
  simp [sieveBox, Fintype.mem_piFinset, forall_and]

/-- A sum over a coordinatewise-filtered box of a product factorises. -/
theorem sum_filter_sieveBox_prod {k M : ℕ} (P : Fin k → ℕ → Prop) [∀ i, DecidablePred (P i)]
    (f : Fin k → ℕ → ℝ) :
    ∑ r ∈ (sieveBox k M).filter (fun r => ∀ i, P i (r i)), ∏ i, f i (r i) =
      ∏ i, ∑ x ∈ (Icc 1 M).filter (P i), f i x := by
  rw [filter_sieveBox_eq, Finset.prod_univ_sum]

/-- `μ(n)² = 1` for squarefree `n`, over `ℝ`. -/
theorem moebius_sq_real_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 = 1 := by
  exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn

/-- `|μ(n)| ≤ 1`, over `ℝ`. -/
theorem abs_moebius_real_le_one (n : ℕ) : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-- `|μ(n)| = μ(n)²`, over `ℝ`. -/
theorem abs_moebius_real_eq_sq (n : ℕ) :
    |((ArithmeticFunction.moebius n : ℤ) : ℝ)| = ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 := by
  rcases eq_or_ne (ArithmeticFunction.moebius n) 0 with h | h
  · simp [h]
  · rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.1 h with h | h <;> simp [h]

/-- `0 ≤ μ(n)² ≤ 1`, over `ℝ`. -/
theorem moebius_sq_real_le_one (n : ℕ) : ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 ≤ 1 := by
  rw [← abs_moebius_real_eq_sq]; exact abs_moebius_real_le_one n

/-- `φ(n) > 0` for `n ≥ 1`, over `ℝ`. -/
theorem totient_real_pos {n : ℕ} (hn : n ≠ 0) : (0 : ℝ) < (n.totient : ℝ) := by
  exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)

/-- Divisibility of tuples passes to products. -/
theorem prod_dvd_prod_of_forall_dvd {k : ℕ} {d r : Fin k → ℕ} (h : ∀ i, d i ∣ r i) :
    ∏ i, d i ∣ ∏ i, r i :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h i

/-- `φ([a, b]) φ((a, b)) = φ(a) φ(b)` for squarefree `a, b`. -/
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

/-- `μ(n) n / φ(n)` is multiplicative over coprime pairs. -/
theorem moebius_mul_div_totient_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ((ArithmeticFunction.moebius (a * b) : ℤ) : ℝ) * ((a * b : ℕ) : ℝ) /
        ((a * b).totient : ℝ) =
      (((ArithmeticFunction.moebius a : ℤ) : ℝ) * a / (a.totient : ℝ)) *
        (((ArithmeticFunction.moebius b : ℤ) : ℝ) * b / (b.totient : ℝ)) :=
  isMultiplicative_mobIdTotAF.map_mul_of_coprime h

end MathlibExt.NumberTheory.MaynardSieve
