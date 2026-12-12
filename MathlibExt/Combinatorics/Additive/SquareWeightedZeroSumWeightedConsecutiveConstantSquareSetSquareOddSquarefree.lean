/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.SquareWeightedDavenportOddSquareLowerBound
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetOddSquareLeNine


/-!
# Consecutive square weights modulo odd squarefree squares

The consecutive constant is nine. Three copies of a scaled obstructing pair,
separated by the two unscaled entries, give the lower bound. Squarefreeness
makes prime divisibility of a weight root imply that its square vanishes.
The upper bound holds for every odd square.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 39.
-/

namespace MetaMathlibExt

private theorem squarefree_dvd_of_prime_divisors (m a : ℕ) (hm : Squarefree m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ a) : m ∣ a := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd a m).mpr
  intro p k hp hpk
  have hk : k ≤ 1 := (hp.pow_dvd_iff_le_factorization hm.ne_zero).mp hpk |>.trans
    (hm.natFactorization_le_one p)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp
  · simpa only [pow_one] using h p hp (by simpa only [pow_one] using hpk)

private def separatedPairs (m u v : ℕ) : Fin 8 → ℕ :=
  ![m * u, m * v, u, m * u, m * v, v, m * u, m * v]

private theorem no_squareWeightedBlock_separatedPairs
    (n m u v : ℕ) (hnm : n = m ^ 2) (hm : Squarefree m)
    (hpair : ∀ p : ℕ, p.Prime → p ∣ m →
      ∀ a b : ℕ, p ∣ a ^ 2 * u + b ^ 2 * v → p ∣ a ∧ p ∣ b) :
    ¬ HasConsecutiveWeightedZeroSumSubseq (squareSet n)
      (fun i => (separatedPairs m u v i : ZMod n)) := by
  classical
  let : NeZero n := ⟨hnm ▸ pow_ne_zero 2 hm.ne_zero⟩
  rintro h
  obtain ⟨s, t, hst, a, ha, hsum⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp h
  let I := Finset.Icc s t
  have hroot (i : Fin 8) : ∃ r : ℕ,
      (r : ZMod n) ^ 2 = (if i ∈ I then a i else 0) ∧ (i ∉ I → r = 0) := by
    by_cases hi : i ∈ I
    · obtain ⟨-, y, hy⟩ := mem_squareSet_iff.mp (ha i hi)
      exact ⟨y.val, by simp [hi, hy], by simp [hi]⟩
    · exact ⟨0, by simp [hi], fun _ => rfl⟩
  choose r hr hout using hroot
  have hnat : m ^ 2 ∣ ∑ i, r i ^ 2 * separatedPairs m u v i := by
    rw [← hnm]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hr, ite_mul, zero_mul,
      Finset.sum_ite_mem, Finset.univ_inter] using hsum
  have hzero (i : Fin 8) (hi : i ∈ I) (hd : m ∣ r i) : False := by
    have hz : (r i : ZMod n) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, hnm]
      exact pow_dvd_pow_of_dvd hd 2
    exact (mem_squareSet_iff.mp (ha i hi)).1 ((ite_eq_left hi ▸ hr i).symm.trans hz)
  have hpair_m (a b : ℕ) (h : m ∣ a ^ 2 * u + b ^ 2 * v) : m ∣ a ∧ m ∣ b := by
    constructor
    · exact squarefree_dvd_of_prime_divisors m a hm fun p hp hpm =>
        (hpair p hp hpm a b (hpm.trans h)).1
    · exact squarefree_dvd_of_prime_divisors m b hm fun p hp hpm =>
        (hpair p hp hpm a b (hpm.trans h)).2
  by_cases hu : (2 : Fin 8) ∈ I ∨ (5 : Fin 8) ∈ I
  · have hsplit : (∑ i, r i ^ 2 * separatedPairs m u v i) =
        r 2 ^ 2 * u + r 5 ^ 2 * v +
          m * ((r 0 ^ 2 + r 3 ^ 2 + r 6 ^ 2) * u +
            (r 1 ^ 2 + r 4 ^ 2 + r 7 ^ 2) * v) := by
      simp [separatedPairs, Fin.sum_univ_succ]
      ring
    have hd : m ∣ r 2 ^ 2 * u + r 5 ^ 2 * v := by
      exact (Nat.dvd_add_iff_left (dvd_mul_right m _)).mpr
        ((dvd_pow_self m two_ne_zero).trans (hsplit ▸ hnat))
    obtain ⟨h₂, h₅⟩ := hpair_m _ _ hd
    rcases hu with h₂mem | h₅mem
    · exact hzero 2 h₂mem h₂
    · exact hzero 5 h₅mem h₅
  · have h₂ : ¬(s.val ≤ 2 ∧ 2 ≤ t.val) := fun h => hu (Or.inl (Finset.mem_Icc.mpr h))
    have h₅ : ¬(s.val ≤ 5 ∧ 5 ≤ t.val) := fun h => hu (Or.inr (Finset.mem_Icc.mpr h))
    let x : Fin 8 := ⟨3 * (s.val / 3), by omega⟩
    let y : Fin 8 := ⟨3 * (s.val / 3) + 1, by omega⟩
    have hxy : x ≠ y := by
      intro h
      have := congrArg Fin.val h
      dsimp [x, y] at this
      omega
    have hindices (i : Fin 8) (hi : i ∈ I) : i = x ∨ i = y := by
      obtain ⟨hsi, hit⟩ := Finset.mem_Icc.mp hi
      have hsiv : s.val ≤ i.val := hsi
      have hitv : i.val ≤ t.val := hit
      have hv : i.val = x.val ∨ i.val = y.val := by dsimp [x, y]; omega
      exact hv.imp Fin.ext Fin.ext
    have htx : separatedPairs m u v x = m * u := by
      have hx : x.val = 0 ∨ x.val = 3 ∨ x.val = 6 := by dsimp [x]; omega
      rcases hx with hx | hx | hx
      · rw [show x = 0 from Fin.ext hx]; rfl
      · rw [show x = 3 from Fin.ext hx]; rfl
      · rw [show x = 6 from Fin.ext hx]; rfl
    have hty : separatedPairs m u v y = m * v := by
      have hy : y.val = 1 ∨ y.val = 4 ∨ y.val = 7 := by dsimp [y]; omega
      rcases hy with hy | hy | hy
      · rw [show y = 1 from Fin.ext hy]; rfl
      · rw [show y = 4 from Fin.ext hy]; rfl
      · rw [show y = 7 from Fin.ext hy]; rfl
    have hsplit : (∑ i, r i ^ 2 * separatedPairs m u v i) =
        m * (r x ^ 2 * u + r y ^ 2 * v) := by
      calc
        _ = ∑ i : Fin 8,
            ((if i = x then r x ^ 2 * (m * u) else 0) +
              (if i = y then r y ^ 2 * (m * v) else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hix : i = x
          · subst i; simp [hxy, htx]
          · by_cases hiy : i = y
            · subst i; simp [hxy.symm, hty]
            · have hi : i ∉ I := fun hi => (hindices i hi).elim hix hiy
              simp [hout i hi, hix, hiy]
        _ = _ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring
    have hd : m ∣ r x ^ 2 * u + r y ^ 2 * v := by
      rw [hsplit, pow_two, Nat.mul_dvd_mul_iff_left hm.ne_zero.bot_lt] at hnat
      exact hnat
    obtain ⟨hx, hy⟩ := hpair_m _ _ hd
    have hs : s ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hst⟩
    rcases hindices s hs with he | he
    · exact hzero s hs (he.symm ▸ hx)
    · exact hzero s hs (he.symm ▸ hy)

/-- **Consecutive square-weighted constant of the square of an odd squarefree number.** Let $m$
be an odd squarefree natural number and let $n = m^2$ with $n \ge 2$. Write $S(n)$ for the set
of nonzero squares of $\mathbb{Z}/n\mathbb{Z}$. Then there is a positive length $k$ such that
every sequence $x_1, \dots, x_k$ in $\mathbb{Z}/n\mathbb{Z}$ has a nonempty block of
consecutive terms $x_i, \dots, x_j$ and weights $a_i, \dots, a_j \in S(n)$ with
$a_i x_i + \dots + a_j x_j = 0$, and the consecutive $S(n)$-weighted zero-sum constant
$C_{S(n)}$, the least such $k$, equals $9$.

The hypothesis $n \ge 2$ is the paper's standing convention.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 39. -/
public theorem weightedConsecutiveConstant_squareSet_square_oddSquarefree
    (n m : ℕ) (hn : 2 ≤ n) (hnm : n = m ^ 2) (hmOdd : Odd m)
    (hmSquarefree : Squarefree m) :
    (weightedConsecutiveDefiningSet n (squareSet n)).Nonempty ∧
      weightedConsecutiveConstant n (squareSet n) = 9
    := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hnonempty : (weightedConsecutiveDefiningSet n (squareSet n)).Nonempty := by
    obtain ⟨hpos, hforce⟩ :=
      (consecutive_constant_eq_card (ZMod n)).1
    refine ⟨Fintype.card (ZMod n), mem_weightedConsecutiveDefiningSet.mpr
      ⟨hpos, fun S => ?_⟩⟩
    obtain ⟨s, t, hst, a, ha, hz⟩ := hforce S
    refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
      ⟨s, t, hst, fun _ => 1, fun _ _ => ?_, ?_⟩
    · exact mem_squareSet_iff.mpr ⟨one_ne_zero, 1, by simp⟩
    · simp only [one_mul]
      calc
        ∑ i ∈ Finset.Icc s t, S i = ∑ i ∈ Finset.Icc s t, a i • S i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [show a i = 1 from ha i hi, one_zsmul]
        _ = 0 := hz
  refine ⟨hnonempty, ?_⟩
  have hnOdd : Odd n := hnm ▸ hmOdd.pow
  have hsquare : IsSquare n := ⟨m, by simpa only [pow_two] using hnm⟩
  apply le_antisymm (weightedConsecutiveConstant_squareSet_oddSquare_le_nine n hn hnOdd hsquare)
  obtain ⟨u, v, -, -, hpair⟩ := exists_pair_units_avoiding_prime_squareWeights n hn hnOdd
  have hbad : ¬ HasConsecutiveWeightedZeroSumSubseq (squareSet n)
      (fun i => (separatedPairs m u.val v.val i : ZMod n)) := by
    apply no_squareWeightedBlock_separatedPairs n m u.val v.val hnm hmSquarefree
    intro p hp hpm a b hab
    have : Fact p.Prime := ⟨hp⟩
    have hpn : p ∣ n := by rw [hnm, pow_two]; exact hpm.mul_right m
    have hred : (fun j : Fin 2 => (ZMod.cast (![u, v] j) : ZMod p)) =
        ![(u.val : ZMod p), (v.val : ZMod p)] := by
      funext j
      fin_cases j <;> exact ZMod.cast_eq_val _
    have hpairs := hpair p hp hpn
    rw [hred] at hpairs
    exact dvd_roots_of_square_pair_sum hpairs hab
  change 9 ≤ sInf (weightedConsecutiveDefiningSet n (squareSet n))
  apply le_csInf hnonempty
  intro k hk
  by_contra! hlt
  have hk8 : k ≤ 8 := by omega
  let e : Fin k ↪ Fin 8 := Fin.castLEEmb hk8
  obtain ⟨s, t, hst, a, ha, hsum⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp
    ((mem_weightedConsecutiveDefiningSet.mp hk).2
      (fun i => (separatedPairs m u.val v.val (e i) : ZMod n)))
  let w (i : Fin 8) := if hi : i.val < k then a ⟨i.val, hi⟩ else 1
  have hw (i : Fin k) : w (e i) = a i := by simp [w, e, i.isLt]
  have hI : (Finset.Icc s t).map e = Finset.Icc (e s) (e t) :=
    Fin.map_castLEEmb_Icc s t hk8
  apply hbad
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨e s, e t, hst, w, ?_, ?_⟩
  · rw [← hI]
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    rw [hw]
    exact ha j hj
  · simpa only [← hI, Finset.sum_map, hw] using hsum

end MetaMathlibExt
