/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiAgreementCoprimeLift
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePower
import MathlibExt.NumberTheory.UnitSquareThreeSumset

/-!
# Jacobi-weighted zero sums from three coprime terms

For a squarefree modulus whose prime divisors are at least seven, two coprime terms at
every prime and three at one prime force a zero sum with weights in the Jacobi kernel.
Unit weights cancel the sequence at the other primes; prescribed square classes at the
chosen prime make each weight's product of local Jacobi symbols one. The Chinese
remainder theorem combines the local weights.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7
(arXiv:2111.14477), Lemma 22 (`jis-2024-24.1.7-lem-22`).
-/

namespace MetaMathlibExt

private theorem jacobi_prod (a : ℤ) (s : Finset ℕ) (hs : ∀ q ∈ s, q ≠ 0) :
    jacobiSym a (∏ q ∈ s, q) = ∏ q ∈ s, jacobiSym a q := by
  simpa only [Finset.prod_toList, Finset.prod_map_toList] using
    (jacobiSym.list_prod_right (a := a) (l := s.toList)
      (fun q hq => hs q (Finset.mem_toList.mp hq)))

private theorem prime_class_zero_sum (p k : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (x : Fin k → ZMod p) (h3 : 3 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card)
    (f : Fin k → Bool) :
    ∃ a : Fin k → ZMod p,
      (∀ i, IsUnit (a i) ∧ jacobiSym (a i).val p = if f i then 1 else -1) ∧
      ∑ i, a i * x i = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    ((ZMod.ringChar_zmod_n p).trans_ne (by omega))
  have hgu : IsUnit g := isUnit_iff_ne_zero.mpr fun h => hg (h.symm ▸ IsSquare.zero)
  let v (i : Fin k) : ZMod p := if f i then 1 else g
  have hv (i : Fin k) : IsUnit (v i) := by
    cases h : f i with
    | false => simpa only [v, h, Bool.false_eq_true, ↓reduceIte] using hgu
    | true => simp only [v, h, ↓reduceIte, isUnit_one]
  have square_sign (a : ZMod p) (hu : IsUnit a) (b : Bool)
      (hb : (∃ y : ZMod p, IsUnit y ∧ y ^ 2 = a) ↔ b = true) :
      jacobiSym a.val p = if b then 1 else -1 := by
    cases b with
    | false =>
      apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      rintro ⟨y, hy⟩
      have hyu : IsUnit y := (IsUnit.mul_iff.mp (hy ▸ hu)).1
      exact Bool.false_ne_true (hb.mp ⟨y, hyu, by simpa [pow_two] using hy.symm⟩)
    | true =>
      obtain ⟨y, hyu, hy⟩ := hb.mpr rfl
      have hcop : (y.val : ℤ).gcd p = 1 := by
        simpa only [Int.gcd_natCast_natCast, IsUnit.unit_spec] using
          ZMod.val_coe_unit_coprime hyu.unit
      have hcast : (((y.val : ℤ) ^ 2 : ℤ) : ZMod p) = ((a.val : ℤ) : ZMod p) := by
        simpa only [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val] using hy
      exact (jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff ..).mp hcast)).symm.trans
        (jacobiSym.sq_one' hcop)
  have hvJ (i : Fin k) : jacobiSym (v i).val p = if f i then 1 else -1 := by
    apply square_sign (v i) (hv i) (f i)
    cases h : f i with
    | true =>
      simp only [v, h, ↓reduceIte]
      exact ⟨fun _ => trivial, fun _ => ⟨1, isUnit_one, one_pow _⟩⟩
    | false =>
      simp only [v, h, Bool.false_eq_true, ↓reduceIte, iff_false]
      rintro ⟨y, -, hy⟩
      exact hg ⟨y, by simpa [pow_two] using hy.symm⟩
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 3)
    (by simpa only [Fintype.card_fin] using h3)
  let s := Finset.univ.map e
  have hthree := unit_square_class_three_sumset_eq_univ p 1 hp h7 (by decide)
  rw [Nat.pow_one] at hthree
  obtain ⟨c, hc, hsum⟩ := hthree
    (fun j => x (e j)) (fun j => by
      have h := (ZMod.isUnit_iff_coprime (x (e j)).val p).mpr
        (Finset.mem_filter.mp (he ⟨j, rfl⟩)).2
      simpa only [ZMod.natCast_zmod_val] using h)
    (fun j => f (e j)) (-∑ i ∈ Finset.univ \ s, v i * x i)
  let a := Function.extend e c v
  have ha (j : Fin 3) : a (e j) = c j := e.injective.extend_apply c v j
  have ha_rest (i : Fin k) (hi : i ∉ s) : a i = v i :=
    Function.extend_apply' c v i (fun ⟨j, hj⟩ => hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩))
  refine ⟨a, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ s
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      rw [ha]
      exact ⟨(hc j).1, square_sign (c j) (hc j).1 (f (e j)) (hc j).2⟩
    · rw [ha_rest i hi]
      exact ⟨hv i, hvJ i⟩
  · rw [← Finset.sum_sdiff (Finset.subset_univ s)]
    have hrest : ∑ i ∈ Finset.univ \ s, a i * x i = ∑ i ∈ Finset.univ \ s, v i * x i :=
      Finset.sum_congr rfl fun i hi => by rw [ha_rest i (Finset.mem_sdiff.mp hi).2]
    rw [hrest, Finset.sum_map]
    simp only [ha, hsum, add_neg_cancel]

@[expose] public section

set_option quotPrecheck false in
/-- `x : Fin k → ZMod n` is an `A`-weighted zero-sum sequence. -/
local notation "IsWeightedZeroSum" n:max k:max A:max x:max =>
  ∃ a : Fin k → ZMod n, (∀ i, a i ∈ A) ∧ ∑ i, a i * x i = 0


/-- **Three terms coprime to one prime force a Jacobi-weighted zero sum.** Let $n$ be a squarefree
natural number all of whose prime divisors are at least $7$, let
$\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$, and let $S(n)$ be the set of units $u$ of $\mathbb{Z}_n$
whose Jacobi symbol $(a/n)$ is $1$, where $0 \le a < n$ is the representative of $u$. Let
$(x_1, \dots, x_k)$ be a sequence in $\mathbb{Z}_n$, and call $x_i$ coprime to a prime $p$ when its
representative in $\{0, \dots, n-1\}$ is. Suppose that for every prime divisor $p$ of $n$ at least
two indices $i$ have $x_i$ coprime to $p$, and that for some prime divisor $p$ of $n$ at least
three indices $i$ have $x_i$ coprime to $p$. Then there are $a_1, \dots, a_k \in S(n)$ with
$a_1 x_1 + \dots + a_k x_k = 0$, that is, the sequence is an $S(n)$-weighted zero-sum sequence.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Lemma 22
(`jis-2024-24.1.7-lem-22`). -/
public theorem jacobi_weighted_zero_sum_of_three_coprime (n k : ℕ) (hsf : Squarefree n)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) (x : Fin k → ZMod n)
    (h2 : ∀ p ∈ n.primeFactors, 2 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card)
    (h3 : ∃ p ∈ n.primeFactors, 3 ≤ (Finset.univ.filter fun i => Nat.Coprime (x i).val p).card) :
    IsWeightedZeroSum n k (jacobiOneSet n) x := by
  classical
  have : NeZero n := ⟨hsf.ne_zero⟩
  let ρ (q : ℕ) (hq : q ∈ n.primeFactors) :=
    ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q)
  have hcop (q : ℕ) (hq : q ∈ n.primeFactors) (i : Fin k) :
      Nat.Coprime (ρ q hq (x i)).val q ↔ Nat.Coprime (x i).val q := by
    have : NeZero q := ⟨(Nat.prime_of_mem_primeFactors hq).ne_zero⟩
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
      ZMod.coprime_mod_iff_coprime]
  have hlocal (q : ℕ) (hq : q ∈ n.primeFactors) :
      ∃ b : Fin k → ZMod q, (∀ i, IsUnit (b i)) ∧ ∑ i, b i * ρ q hq (x i) = 0 := by
    have h := unit_weighted_zero_sum_prime_power q 1 k (Nat.prime_of_mem_primeFactors hq)
      (by have := h7 q hq; omega)
    rw [Nat.pow_one] at h
    exact h (fun i => ρ q hq (x i)) (by simpa only [hcop q hq] using h2 q hq)
  choose! b hb hsum using hlocal
  obtain ⟨p, hp, hp3⟩ := h3
  let s := n.primeFactors.erase p
  let sign (i : Fin k) : ℤ := ∏ q ∈ s, jacobiSym (b q i).val q
  have hsign (i : Fin k) : sign i * sign i = 1 := by
    rw [← pow_two]
    change (∏ q ∈ s, jacobiSym (b q i).val q) ^ 2 = 1
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro q hq
    apply jacobiSym.sq_one
    simpa only [Int.gcd_natCast_natCast, IsUnit.unit_spec] using
      ZMod.val_coe_unit_coprime (hb q (Finset.mem_of_mem_erase hq) i).unit
  let f (i : Fin k) : Bool := decide (sign i = 1)
  obtain ⟨c, hc, hc_sum⟩ := prime_class_zero_sum p k (Nat.prime_of_mem_primeFactors hp)
    (h7 p hp) (fun i => ρ p hp (x i))
    (by simpa only [hcop p hp] using hp3) f
  have hcJ (i : Fin k) : jacobiSym (c i).val p = sign i := by
    rw [(hc i).2]
    rcases mul_self_eq_one_iff.mp (hsign i) with h | h <;> simp [f, h]
  let w (q : ℕ) (i : Fin k) : ZMod q := if h : q = p then h ▸ c i else b q i
  have hwp (i : Fin k) : w p i = c i := by simp [w]
  have hwq (q : ℕ) (h : q ≠ p) (i : Fin k) : w q i = b q i := by simp [w, h]
  have hw (q : ℕ) (hq : q ∈ n.primeFactors) (i : Fin k) : IsUnit (w q i) := by
    by_cases h : q = p
    · subst q; simpa only [hwp] using (hc i).1
    · rw [hwq q h i]; exact hb q hq i
  have hw_sum (q : ℕ) (hq : q ∈ n.primeFactors) :
      ∑ i, w q i * ρ q hq (x i) = 0 := by
    by_cases h : q = p
    · subst q; simpa only [hwp] using hc_sum
    · simpa only [hwq q h] using hsum q hq
  let crt (i : Fin k) := Nat.chineseRemainderOfFinset (fun q => (w q i).val) id n.primeFactors
    (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)
    (fun q hq r hr hqr =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
        (Nat.prime_of_mem_primeFactors hr)).mpr hqr)
  let a (i : Fin k) : ℕ := crt i
  have ha (q : ℕ) (hq : q ∈ n.primeFactors) (i : Fin k) : (a i : ZMod q) = w q i := by
    have : NeZero q := ⟨(Nat.prime_of_mem_primeFactors hq).ne_zero⟩
    exact ((ZMod.natCast_eq_natCast_iff ..).mpr ((crt i).property q hq)).trans
      (ZMod.natCast_zmod_val (w q i))
  have ha_lt (i : Fin k) : (a i : ℕ) < n := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    exact Nat.chineseRemainderOfFinset_lt_prod _ _ _ _
  have haJ (q : ℕ) (hq : q ∈ n.primeFactors) (i : Fin k) :
      jacobiSym (a i : ℕ) q = jacobiSym (w q i).val q :=
    jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr ((crt i).property q hq))
  refine ⟨fun i => (a i : ℕ), fun i => ⟨?_, ?_⟩, ?_⟩
  · apply (ZMod.isUnit_iff_coprime (a i) n).mpr
    apply Nat.coprime_of_dvd
    intro q hq hqa hqn
    have hqmem := Nat.mem_primeFactors.mpr ⟨hq, hqn, hsf.ne_zero⟩
    have hu := hw q hqmem i
    have : Fact q.Prime := ⟨hq⟩
    rw [← ha q hqmem i, (ZMod.natCast_eq_zero_iff ..).mpr hqa] at hu
    exact hu.ne_zero rfl
  · rw [ZMod.val_natCast_of_lt (ha_lt i), ← Nat.prod_primeFactors_of_squarefree hsf,
      jacobi_prod _ _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero),
      ← Finset.mul_prod_erase _ _ hp]
    rw [haJ p hp i, hwp, hcJ]
    have hrest : (∏ q ∈ s, jacobiSym (a i : ℕ) q) = sign i := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [haJ q (Finset.mem_of_mem_erase hq) i, hwq q (Finset.ne_of_mem_erase hq) i]
    rw [hrest]
    exact hsign i
  · let z : ZMod n := ∑ i, (a i : ℕ) * x i
    have hz (q : ℕ) (hq : q ∈ n.primeFactors) : ρ q hq z = 0 := by
      simpa only [z, map_sum, map_mul, map_natCast, ha q hq] using hw_sum q hq
    have hd : n ∣ z.val := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
      by_cases hzero : z.val = 0
      · simp [hzero]
      · apply (Nat.prod_primeFactors_dvd_iff hzero).mpr
        intro q hq
        have hcast : (z.val : ZMod q) = 0 := by
          simpa only [ρ, ZMod.castHom_apply, ZMod.cast_eq_val] using hz q hq
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          (ZMod.natCast_eq_zero_iff ..).mp hcast, hzero⟩
    exact (ZMod.natCast_zmod_val z).symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr hd)

end

end MetaMathlibExt
