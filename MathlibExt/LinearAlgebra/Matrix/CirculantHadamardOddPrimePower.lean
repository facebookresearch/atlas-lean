/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Star
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The odd prime-power obstruction for real circulant Hadamard matrices

A cyclic sign row with Hadamard autocorrelation has nonzero character sums at a primitive
prime-power root and its negative. Ramification makes both sums divisible by the same rational
prime. In each fibre, the two even signs and the two odd signs have bounded sums; the two
character evaluations then force the coefficients to be constant on each prime-length block.
Such a block contributes zero, contradicting the character norm.
-/

namespace CirculantHadamardPrimePower

section

open Matrix

/- The signs defining a real circulant Hadamard matrix have delta autocorrelation. -/
private theorem exists_sign_autocorrelation_of_isHadamard {n : ℕ} [NeZero n] (v : ZMod n → ℝ)
    (h : (circulant v).IsHadamard) :
    ∃ f : ZMod n → ℤ, (∀ i, f i = 1 ∨ f i = -1) ∧
      ∀ t, ∑ i, f i * f (i + t) = if t = 0 then (n : ℤ) else 0 := by
  classical
  have hv (i : ZMod n) : v i = 1 ∨ v i = -1 := by
    simpa using Unitary.mem_iff_eq_one_or_eq_neg_one.mp (h.apply_mem i 0)
  let f (i : ZMod n) : ℤ := if v i = 1 then 1 else -1
  have hf (i : ZMod n) : (f i : ℝ) = v i := by
    rcases hv i with hi | hi <;> norm_num [f, hi]
  refine ⟨f, fun i ↦ ?_, fun t ↦ ?_⟩
  · by_cases hi : v i = 1 <;> simp [f, hi]
  · have hg := congrArg (fun A : Matrix (ZMod n) (ZMod n) ℝ ↦ A 0 (-t)) h.conjTranspose_mul
    apply Int.cast_injective (α := ℝ)
    by_cases ht : t = 0 <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, ht, hf] using hg

/- Evaluating an integer sequence with delta autocorrelation at an `n`-th root `b` has
norm `n` under any integer-algebra automorphism sending `b` to its inverse. -/
private theorem character_norm_of_autocorrelation {n : ℕ} [NeZero n] (f : ZMod n → ℤ)
    (hcor : ∀ t, ∑ i, f i * f (i + t) = if t = 0 then (n : ℤ) else 0)
    {R : Type*} [CommRing R] (σ : R ≃ₐ[ℤ] R) (b : R) (hb : b ^ n = 1) (hσ : σ b * b = 1) :
    let X := ∑ i : ZMod n, (f i : R) * b ^ i.val
    X * σ X = (n : R) := by
  classical
  let χ := AddChar.zmodChar n hb
  have hunit (i : ZMod n) : σ (χ i) * χ i = 1 := by
    simp [χ, AddChar.zmodChar_apply, ← mul_pow, hσ]
  have hcorR (t : ZMod n) : ∑ i, (f i : R) * f (i + t) = if t = 0 then (n : R) else 0 := by
    by_cases ht : t = 0 <;> simpa [ht] using congrArg (Int.castRingHom R) (hcor t)
  change (∑ i, (f i : R) * χ i) * σ (∑ i, (f i : R) * χ i) = _
  calc
    _ = ∑ j, ∑ i, ((f i : R) * χ i) * (f j * σ (χ j)) := by
      simp only [map_sum, map_mul, map_intCast, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ j, ∑ t, ((f j : R) * f (j + t)) * χ t := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      symm
      refine Fintype.sum_equiv (Equiv.addLeft j) _ _ fun t ↦ ?_
      change _ = ((f (j + t) : R) * χ (j + t)) * (f j * σ (χ j))
      rw [AddChar.map_add_eq_mul]
      calc
        _ = ((f j : R) * f (j + t)) * χ t * (σ (χ j) * χ j) := by rw [hunit, mul_one]
        _ = _ := by ring
    _ = ∑ t, (∑ j, (f j : R) * f (j + t)) * χ t := by
      rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = n := by simp [hcorR, ite_mul, χ]

end

section

/- If an automorphism preserves a prime `q` up to associates and `(q ^ e) ^ 2` divides
`x * σ x`, then `q ^ e` divides `x`. -/
private theorem pow_dvd_of_sq_dvd_mul_map {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    (σ : R ≃* R) {q : R} (hq : Prime q) (hσ : Associated q (σ q)) (e : ℕ) (x : R)
    (h : (q ^ e) ^ 2 ∣ x * σ x) : q ^ e ∣ x := by
  have hv : emultiplicity q (σ x) = emultiplicity q x :=
    (emultiplicity_eq_of_associated_left hσ).symm.trans (emultiplicity_map_eq σ)
  rw [← pow_mul, pow_dvd_iff_le_emultiplicity, emultiplicity_mul hq, hv] at h
  rw [pow_dvd_iff_le_emultiplicity]
  cases he : emultiplicity q x with
  | top => exact le_top
  | coe v =>
    rw [he] at h
    have h' : e * 2 ≤ v + v := by exact_mod_cast h
    exact_mod_cast (show e ≤ v by omega)

open NumberField IsCyclotomicExtension

/- For the distinguished primitive root of prime-power order, inversion on the root is
induced by an integral automorphism `σ`. If `p²` divides `x * σ x`, then `p` divides `x`. -/
private theorem exists_conj_prime_pow (p k : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] :
    let z := (zeta_spec (p ^ (k + 1)) ℚ K).toInteger
    ∃ σ : 𝓞 K ≃ₐ[ℤ] 𝓞 K, σ z * z = 1 ∧
      ∀ x : 𝓞 K, (p : 𝓞 K) ^ 2 ∣ x * σ x → (p : 𝓞 K) ∣ x := by
  let hζ := zeta_spec (p ^ (k + 1)) ℚ K
  let hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos (p ^ (k + 1)))
  let τ := fromZetaAut hζ.inv hirr
  let σ := galRestrict ℤ ℚ K (𝓞 K) τ
  refine ⟨σ, ?_, ?_⟩
  · apply RingOfIntegers.coe_injective
    change algebraMap (𝓞 K) K (galRestrict ℤ ℚ K (𝓞 K) τ hζ.toInteger) *
      zeta (p ^ (k + 1)) ℚ K = 1
    rw [algebraMap_galRestrict_apply]
    change τ (zeta (p ^ (k + 1)) ℚ K) * _ = 1
    rw [fromZetaAut_spec hζ.inv hirr, inv_mul_cancel₀ (hζ.ne_zero (NeZero.ne _))]
  · intro x hx
    have hp : Associated (p : 𝓞 K) ((hζ.toInteger - 1) ^ Module.finrank ℚ K) := by
      apply Ideal.span_singleton_eq_span_singleton.mp
      simpa only [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_pow] using
        IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow p k hζ
    exact hp.dvd.trans (pow_dvd_of_sq_dvd_mul_map σ.toMulEquiv hζ.zeta_sub_one_prime
      (hζ.toInteger_isPrimitiveRoot.associated_sub_one_map_sub_one σ) _ x
      ((pow_dvd_pow_of_dvd hp.symm.dvd 2).trans hx))

end

section

open Finset NumberField

private lemma sum_periodic_blocks {R : Type*} [CommRing R] (z : R) (w : ℕ → R) (d n : ℕ) :
    ∑ i ∈ range (d * n), w (i % d) * z ^ i =
      (∑ l ∈ range n, (z ^ d) ^ l) * ∑ r ∈ range d, w r * z ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, add_mul]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro r hr
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hr), pow_add, pow_mul]
    ring

variable {p k : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) (c : ℕ → ℤ)

private lemma sum_eq_reduced :
    ∑ j ∈ range (p ^ (k + 1)), (c j : 𝓞 K) * hζ.toInteger ^ j =
      ∑ j ∈ range (p ^ k * (p - 1)),
        (c j - c (p ^ k * (p - 1) + j % p ^ k)) • hζ.toInteger ^ j := by
  let d := p ^ k
  let n := d * (p - 1)
  let z := hζ.toInteger
  let w (r : ℕ) : 𝓞 K := c (n + r)
  have hz : IsPrimitiveRoot (z ^ d) p :=
    IsPrimitiveRoot.pow (pow_pos hp.out.pos _) hζ.toInteger_isPrimitiveRoot (pow_succ p k)
  have hzero : ∑ j ∈ range (d * p), w (j % d) * z ^ j = 0 := by
    rw [sum_periodic_blocks, hz.geom_sum_eq_zero hp.out.one_lt, zero_mul]
  have hlen : d * p = n + d := by
    change d * p = d * (p - 1) + d
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_one_add_one hp.out.ne_zero]
  rw (occs := .pos [1]) [pow_succ]
  change ∑ j ∈ range (d * p), (c j : 𝓞 K) * z ^ j = _
  rw [← sub_zero (∑ j ∈ range (d * p), (c j : 𝓞 K) * z ^ j), ← hzero,
    ← sum_sub_distrib, hlen, sum_range_add]
  have hlast : ∑ r ∈ range d, ((c (n + r) : 𝓞 K) * z ^ (n + r) -
      w ((n + r) % d) * z ^ (n + r)) = 0 := by
    apply sum_eq_zero
    intro r hr
    simp [w, n, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hr)]
  rw [hlast, add_zero]
  apply sum_congr rfl
  intro j _
  simp [w, zsmul_eq_mul, sub_mul, n, d, z]

/- If every coefficient agrees with the last block at its residue, the sum vanishes. -/
private theorem sum_eq_zero_of_block_eq
    (hc : ∀ l < p, ∀ r < p ^ k, c (p ^ k * l + r) = c (p ^ k * (p - 1) + r)) :
    ∑ j ∈ range (p ^ (k + 1)), (c j : 𝓞 K) * hζ.toInteger ^ j = 0 := by
  rw [sum_eq_reduced]
  apply sum_eq_zero
  intro j hj
  have hd : 0 < p ^ k := pow_pos hp.out.pos _
  have hl : j / p ^ k < p - 1 := (Nat.div_lt_iff_lt_mul hd).mpr (by
    simpa only [Nat.mul_comm (p - 1)] using mem_range.mp hj)
  have he := hc (j / p ^ k) (by omega) (j % p ^ k) (Nat.mod_lt _ hd)
  rw [Nat.add_comm, Nat.mod_add_div] at he
  rw [he, sub_self, zero_smul]

variable [NumberField K] [IsCyclotomicExtension {p ^ (k + 1)} ℚ K]

/- Divisibility in the ring of integers forces coefficients in each residue class
modulo `p ^ k` to agree modulo `p`. -/
private theorem dvd_coeff_sub_of_dvd_sum
    (hs : (p : 𝓞 K) ∣ ∑ j ∈ range (p ^ (k + 1)), (c j : 𝓞 K) * hζ.toInteger ^ j) :
    ∀ l < p, ∀ r < p ^ k, (p : ℤ) ∣ c (p ^ k * l + r) - c (p ^ k * (p - 1) + r) := by
  intro l hl r hr
  by_cases he : l = p - 1
  · simp [he]
  let d := p ^ k
  let b := hζ.integralPowerBasisOfPrimePow
  have hdim : b.dim = d * (p - 1) := by
    simp [b, d, Nat.totient_prime_pow_succ hp.out]
  have hj : d * l + r < b.dim := by
    rw [hdim]
    calc
      d * l + r < d * (l + 1) := by simpa [Nat.mul_succ] using Nat.add_lt_add_left hr (d * l)
      _ ≤ d * (p - 1) := Nat.mul_le_mul_left d (by omega)
  let a (j : ℕ) := c j - c (d * (p - 1) + j % d)
  have hexp : ∑ j ∈ range (p ^ (k + 1)), (c j : 𝓞 K) * hζ.toInteger ^ j =
      b.basis.equivFun.symm (fun i => a i.val) := by
    rw [sum_eq_reduced, Module.Basis.equivFun_symm_apply]
    simp_rw [b.basis_eq_pow]
    change ∑ j ∈ range (d * (p - 1)), a j • hζ.toInteger ^ j =
      ∑ i : Fin b.dim, a i.val • b.gen ^ i.val
    rw [Fin.sum_univ_eq_sum_range (fun j => a j • b.gen ^ j), hdim]
    simp [b]
  obtain ⟨x, hx⟩ := hs
  rw [hexp, ← Int.cast_natCast (R := 𝓞 K) p, ← zsmul_eq_mul] at hx
  have hcoord := congrArg (fun y => b.basis.equivFun y ⟨d * l + r, hj⟩) hx
  refine ⟨b.basis.equivFun x ⟨d * l + r, hj⟩, ?_⟩
  change r < d at hr
  simpa only [LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul, a,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr] using hcoord

end

section

private lemma sum_zmod_val {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n] (g : ℕ → M) :
    ∑ i : ZMod n, g i.val = ∑ j ∈ Finset.range n, g j := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact Fin.sum_univ_eq_sum_range g (n + 1)

private lemma four_blocks {M : Type*} [AddCommMonoid M] {m : ℕ} [NeZero m] (g : ℕ → M) :
    ∑ i : ZMod (4 * m), g i.val = ∑ j ∈ Finset.range m,
      (g j + g (m + j) + g (m + m + j) + g (m + m + m + j)) := by
  rw [sum_zmod_val, show 4 * m = m + m + m + m by omega]
  simp only [Finset.sum_range_add, Finset.sum_add_distrib]

/- For odd `m`, the even and odd lifts of each residue modulo `m` each contribute two signs.
Their sums give the coefficients at `z`, and their differences give the coefficients at `-z`. -/
private theorem exists_parity_fibres {m : ℕ} [NeZero m] (hm : Odd m) (f : ZMod (4 * m) → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) {R : Type*} [CommRing R] (z : R) (hz : z ^ m = 1) :
    ∃ E O : ℕ → ℤ,
      (∀ j < m, (E j = -2 ∨ E j = 0 ∨ E j = 2) ∧ (O j = -2 ∨ O j = 0 ∨ O j = 2)) ∧
      (∑ i : ZMod (4 * m), (f i : R) * z ^ i.val =
        ∑ j ∈ Finset.range m, ((E j + O j : ℤ) : R) * z ^ j) ∧
      (∑ i : ZMod (4 * m), (f i : R) * (-z) ^ i.val =
        ∑ j ∈ Finset.range m, ((E j - O j : ℤ) : R) * z ^ j) := by
  let s (j : ℕ) := f (j : ZMod (4 * m))
  let a (j : ℕ) := s j + s (m + m + j)
  let b (j : ℕ) := s (m + j) + s (m + m + m + j)
  let E (j : ℕ) := if Even j then a j else b j
  let O (j : ℕ) := if Even j then b j else a j
  have pair (i k : ℕ) : s i + s k = -2 ∨ s i + s k = 0 ∨ s i + s k = 2 := by
    dsimp [s]
    rcases hf (i : ZMod (4 * m)) with h | h <;> rcases hf (k : ZMod (4 * m)) with h' | h' <;>
      omega
  have blocks (x : R) : ∑ i : ZMod (4 * m), (f i : R) * x ^ i.val =
      ∑ j ∈ Finset.range m, ((s j : R) * x ^ j + (s (m + j) : R) * x ^ (m + j) +
        (s (m + m + j) : R) * x ^ (m + m + j) +
        (s (m + m + m + j) : R) * x ^ (m + m + m + j)) := by
    simpa only [s, ZMod.natCast_zmod_val] using
      four_blocks (m := m) (fun j ↦ (s j : R) * x ^ j)
  refine ⟨E, O, ?_, ?_, ?_⟩
  · intro j _
    have ha := pair j (m + m + j)
    have hb := pair (m + j) (m + m + m + j)
    by_cases h : Even j <;> simp [E, O, a, b, h, ha, hb]
  · rw [blocks]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : Even j <;>
      simp [E, O, a, b, h, pow_add, hz] <;> ring
  · rw [blocks]
    apply Finset.sum_congr rfl
    intro j _
    have hn : (-z) ^ m = -1 := by rw [hm.neg_pow, hz]
    by_cases h : Even j
    · simp [E, O, a, b, h, pow_add, hn, h.neg_pow]
      ring
    · simp [E, O, a, b, h, pow_add, hn, (Nat.not_even_iff_odd.mp h).neg_pow]
      ring

end

section

private lemma not_dvd_two {p : ℕ} (hp : p.Prime) (ho : Odd p) : ¬ (p : ℤ) ∣ 2 := by
  have h : ¬ p ∣ 2 := by
    intro h
    have := (Nat.dvd_prime Nat.prime_two).1 h
    rcases this with h | h
    · exact hp.ne_one h
    · subst p; exact (by decide : ¬ Odd 2) ho
  exact_mod_cast h

private lemma equal_pair_sum {p : ℕ} (hp : p.Prime) (ho : Odd p) {x y : ℤ}
    (hx : x = -2 ∨ x = 0 ∨ x = 2) (hy : y = -2 ∨ y = 0 ∨ y = 2)
    (hd : (p : ℤ) ∣ x - y) : x = y := by
  have h2 := not_dvd_two hp ho
  have h4 : ¬ (p : ℤ) ∣ 4 := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num, (Nat.prime_iff_prime_int.mp hp).dvd_mul]
    simp [h2]
  rcases hx with (rfl | rfl | rfl) <;> rcases hy with (rfl | rfl | rfl) <;>
    norm_num at hd ⊢ <;> simp_all

-- Recover the two bounded coefficients from their sum and difference modulo p.
private lemma parity_pair_eq {p : ℕ} (hp : p.Prime) (ho : Odd p) {x y u v : ℤ}
    (hx : x = -2 ∨ x = 0 ∨ x = 2) (hy : y = -2 ∨ y = 0 ∨ y = 2)
    (hu : u = -2 ∨ u = 0 ∨ u = 2) (hv : v = -2 ∨ v = 0 ∨ v = 2)
    (hs : (p : ℤ) ∣ (x + u) - (y + v)) (hd : (p : ℤ) ∣ (x - u) - (y - v)) :
    x = y ∧ u = v := by
  have h2 := not_dvd_two hp ho
  have hprime := Nat.prime_iff_prime_int.mp hp
  have hsum : (p : ℤ) ∣ 2 * (x - y) := by convert! dvd_add hs hd using 1; ring
  have hdiff : (p : ℤ) ∣ 2 * (u - v) := by convert! dvd_sub hs hd using 1; ring
  exact ⟨equal_pair_sum hp ho hx hy ((hprime.dvd_mul.mp hsum).resolve_left h2),
    equal_pair_sum hp ho hu hv ((hprime.dvd_mul.mp hdiff).resolve_left h2)⟩

-- A shared interface for the two twist evaluations and the last-coefficient comparison.
private lemma vanish_against_period {R : Type*} [CommRing R] {p k : ℕ} (hp : p.Prime)
    (ho : Odd p) (z : R) (E O : ℕ → ℤ)
    (hb : ∀ j < p ^ (k + 1),
      (E j = -2 ∨ E j = 0 ∨ E j = 2) ∧ (O j = -2 ∨ O j = 0 ∨ O j = 2))
    (coord : ∀ c : ℕ → ℤ, (p : R) ∣ ∑ j ∈ Finset.range (p ^ (k + 1)), (c j : R) * z ^ j →
      ∀ l < p, ∀ r < p ^ k, (p : ℤ) ∣ c (p ^ k * l + r) - c (p ^ k * (p - 1) + r))
    (vanish : ∀ c : ℕ → ℤ, (∀ l < p, ∀ r < p ^ k,
      c (p ^ k * l + r) = c (p ^ k * (p - 1) + r)) →
      ∑ j ∈ Finset.range (p ^ (k + 1)), (c j : R) * z ^ j = 0)
    (hplus : (p : R) ∣ ∑ j ∈ Finset.range (p ^ (k + 1)), ((E j + O j : ℤ) : R) * z ^ j)
    (hminus : (p : R) ∣ ∑ j ∈ Finset.range (p ^ (k + 1)), ((E j - O j : ℤ) : R) * z ^ j) :
    ∑ j ∈ Finset.range (p ^ (k + 1)), ((E j + O j : ℤ) : R) * z ^ j = 0 := by
  apply vanish (fun j ↦ E j + O j)
  intro l hl r hr
  have hlt (a : ℕ) (h : a < p) : p ^ k * a + r < p ^ (k + 1) := by
    calc
      _ < p ^ k * (a + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ p ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ h
  have b₁ := hb _ (hlt l hl)
  have b₂ := hb _ (hlt _ (Nat.sub_lt hp.pos (by decide : 0 < 1)))
  obtain ⟨he, ho'⟩ := parity_pair_eq hp ho b₁.1 b₂.1 b₁.2 b₂.2
    (coord (fun j ↦ E j + O j) hplus l hl r hr) (coord (fun j ↦ E j - O j) hminus l hl r hr)
  exact congrArg₂ (· + ·) he ho'

end

section

-- Rational primes occur twice already; deeper divisibility is unnecessary for these bounded fibres.
private lemma character_inputs {R : Type*} [CommRing R] {p k : ℕ} (hk : 0 < k)
    (z : R) (σ : R ≃+* R) (hs : σ z * z = 1) (hz : z ^ (p ^ (k + 1)) = 1) :
    z ^ (4 * p ^ (k + 1)) = 1 ∧ (-z) ^ (4 * p ^ (k + 1)) = 1 ∧
    σ (-z) * (-z) = 1 ∧ (p : R) ^ 2 ∣ ((4 * p ^ (k + 1) : ℕ) : R) := by
  have hn : z ^ (4 * p ^ (k + 1)) = 1 := by rw [Nat.mul_comm, pow_mul, hz, one_pow]
  refine ⟨hn, ?_, by simpa only [map_neg, neg_mul_neg] using hs, ?_⟩
  · rw [((by decide : Even 4).mul_right _).neg_pow, hn]
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    use 4 * (p : R) ^ b
    push_cast
    simp only [pow_succ]
    ring

end

open scoped NumberField
open IsCyclotomicExtension

-- Both sign evaluations lie in the field of p-power conductor; neither requires a fourth root.
private lemma impossible_sign_row {p k : ℕ} [hp : Fact p.Prime] (ho : Odd p) (hk : 0 < k)
    (f : ZMod (4 * p ^ (k + 1)) → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hc : ∀ t, ∑ i, f i * f (i + t) = if t = 0 then ((4 * p ^ (k + 1) : ℕ) : ℤ) else 0) :
    False := by
  let m := p ^ (k + 1)
  let K := CyclotomicField m ℚ
  have : IsCyclotomicExtension {p ^ (k + 1)} ℚ K :=
    CyclotomicField.isCyclotomicExtension (p ^ (k + 1)) ℚ
  let hζ := zeta_spec (p ^ (k + 1)) ℚ K
  let z : 𝓞 K := hζ.toInteger
  have hz : z ^ m = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  obtain ⟨σ, hσ, ram⟩ := exists_conj_prime_pow p k K
  obtain ⟨hpz, hnz, hσn, hd⟩ := character_inputs (p := p) hk z σ.toRingEquiv hσ hz
  let X (b : 𝓞 K) := ∑ i : ZMod (4 * m), (f i : 𝓞 K) * b ^ i.val
  have npos : X z * σ (X z) = ((4 * m : ℕ) : 𝓞 K) :=
    character_norm_of_autocorrelation f hc σ z hpz hσ
  have nneg : X (-z) * σ (X (-z)) = ((4 * m : ℕ) : 𝓞 K) :=
    character_norm_of_autocorrelation f hc σ (-z) hnz hσn
  have dpos := ram (X z) (npos.symm ▸ hd)
  have dneg := ram (X (-z)) (nneg.symm ▸ hd)
  obtain ⟨E, O, hbound, ep, en⟩ := exists_parity_fibres (m := m) ho.pow f hf z hz
  change X z = _ at ep
  change X (-z) = _ at en
  have hzsum := vanish_against_period (k := k) hp.out ho z E O hbound
    (fun c h ↦ dvd_coeff_sub_of_dvd_sum hζ c h) (sum_eq_zero_of_block_eq hζ)
    (ep ▸ dpos) (en ▸ dneg)
  have hzero : X z = 0 := ep.trans hzsum
  rw [hzero, zero_mul] at npos
  exact (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by decide) (pow_ne_zero _ hp.out.ne_zero)))
    npos.symm

end CirculantHadamardPrimePower

open CirculantHadamardPrimePower in
/-- **A real circulant Hadamard matrix cannot have an odd prime-power square parameter.**
Let $p$ be an odd prime and $a$ a positive integer. No real circulant matrix of order
$4p^{2a}$ is Hadamard. There is no symmetry assumption on its generator.

Source: R. J. Turyn, *Character sums and difference sets*, Pacific J. Math. 15 (1965), 319–346,
[Corollary 2 to Theorem 6, p. 333](https://doi.org/10.2140/pjm.1965.15.319), for the exclusion
of cyclic Hadamard difference sets with prime-power parameter.

Source: K. H. Leung and B. Schmidt, *New restrictions on possible orders of circulant Hadamard
matrices*, Des. Codes Cryptogr. 64 (2012), 143–151,
[authors' copy](https://personal.ntu.edu.sg/bernhard/Publications/pub/chdm.pdf), §1, Result 1.2,
p. 2, for the order restriction for circulant Hadamard matrices. The direct sign-row proof using a
parity twist in the prime-power cyclotomic field is derived here. -/
public theorem Matrix.not_isHadamard_circulant_of_odd_prime_power {n p a : ℕ} [NeZero n]
    (hp : p.Prime) (ho : Odd p) (ha : 0 < a) (hn : n = 4 * p ^ (2 * a)) (v : ZMod n → ℝ) :
    ¬ (circulant v).IsHadamard := by
  have : Fact p.Prime := ⟨hp⟩
  let k := 2 * a - 1
  have hk : 0 < k := by dsimp [k]; omega
  have he : 2 * a = k + 1 := by dsimp [k]; omega
  rw [he] at hn
  subst n
  intro h
  obtain ⟨f, hf, hc⟩ := exists_sign_autocorrelation_of_isHadamard v h
  exact impossible_sign_row ho hk f hf hc
