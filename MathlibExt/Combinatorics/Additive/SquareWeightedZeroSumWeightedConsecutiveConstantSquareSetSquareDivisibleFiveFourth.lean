/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumFivePower


/-!
# Square-weighted consecutive constants for squares divisible by 625

For a square modulus at least two that is divisible by 625, the nonzero-square-weighted
consecutive constant is at most seven. The proof reduces to the full power of five in the
modulus. For seven terms modulo an even power of five with exponent at least four, a term divisible
by 25 gives a one-term zero sum; otherwise four terms are units or have valuation exactly one, and
the four-unit zero-sum lemma applies after rescaling in the latter case.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, Corollary 38.
-/

namespace MetaMathlibExt

private theorem squareWeightedBlock_seven_fivePower (r : ℕ) (hrEven : Even r) (hrFour : 4 ≤ r)
    (S : Fin 7 → ZMod (5 ^ r)) :
    HasConsecutiveWeightedZeroSumSubseq (squareSet (5 ^ r)) S := by
  classical
  have hp : Nat.Prime 5 := by decide
  have hr : 0 < r := by omega
  have : NeZero (5 ^ r) := ⟨pow_ne_zero _ (by decide)⟩
  have : Fact (1 < 5 ^ r) := ⟨one_lt_pow₀ (by decide) hr.ne'⟩
  by_cases hzero : ∃ i, 25 ∣ (S i).val
  · obtain ⟨i, hi⟩ := hzero
    obtain ⟨j, hj⟩ : ∃ j : ℕ, r = 2 * j + 4 := by
      obtain ⟨t, ht⟩ := hrEven
      exact ⟨t - 2, by omega⟩
    subst r
    let w : ZMod (5 ^ (2 * j + 4)) := (5 ^ (2 * j + 2) : ℕ)
    have hw : w ∈ squareSet (5 ^ (2 * j + 4)) := by
      refine ⟨?_, (5 : ZMod _) ^ (j + 1), ?_⟩
      · intro hz
        have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
        have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 5)).mp hd
        omega
      · simp only [w, ← pow_mul]
        rw [show (j + 1) * 2 = 2 * j + 2 by omega, Nat.cast_pow]
        rfl
    have hsum : w * S i = 0 := by
      rw [← ZMod.natCast_zmod_val (S i), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have heq : 5 ^ (2 * j + 4) = 5 ^ (2 * j + 2) * 25 := by
        rw [show 2 * j + 4 = (2 * j + 2) + 2 by omega, pow_add]
        rfl
      exact heq.dvd.trans (Nat.mul_dvd_mul_left _ hi)
    apply hasConsecutiveWeightedZeroSumSubseq_iff.mpr
    exact ⟨i, i, le_rfl, fun _ => w, by simpa using hw, by simpa using hsum⟩
  push Not at hzero
  let J : Finset (Fin 7) := Finset.univ.filter fun i => ¬5 ∣ (S i).val
  by_cases hJ : 4 ≤ J.card
  · have hS := unitSquareWeightedZeroSum_modFivePower_of_four_units r 7 hr S
      ⟨J, hJ, fun i hi => by
        rw [← ZMod.natCast_zmod_val (S i)]
        exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr (Finset.mem_filter.mp hi).2⟩
    obtain ⟨a, ha, hsum⟩ := hS
    refine ⟨Finset.univ, Finset.univ_nonempty, ⟨0, 6, by ext i; simp; omega⟩,
      a, ?_, by simpa using hsum⟩
    intro i _
    obtain ⟨u, hu, heq⟩ := ha i
    exact ⟨heq ▸ (hu.pow 2).ne_zero, u, heq⟩
  · let K : Finset (Fin 7) := Finset.univ.filter fun i => 5 ∣ (S i).val
    have hK : 4 ≤ K.card := by
      have hcard := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 7))) (fun i => 5 ∣ (S i).val)
      change K.card + J.card = 7 at hcard
      omega
    let T : Fin 7 → ZMod (5 ^ (r - 1)) := fun i =>
      if 5 ∣ (S i).val then ((S i).val / 5 : ℕ) else (5 * (S i).val : ℕ)
    have hTunit (i : Fin 7) (hi : i ∈ K) : IsUnit (T i) := by
      have hd : 5 ∣ (S i).val := (Finset.mem_filter.mp hi).2
      simp only [T, ite_eq_left hd]
      apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega : 0 < r - 1)).mpr
      intro h
      apply hzero i
      have heq : (S i).val = 5 * ((S i).val / 5) := (Nat.mul_div_cancel' hd).symm
      rw [heq]
      exact Nat.mul_dvd_mul_left 5 h
    obtain ⟨a, ha, hsum⟩ := unitSquareWeightedZeroSum_modFivePower_of_four_units
      (r - 1) 7 (by omega) T ⟨K, hK, hTunit⟩
    choose u hu heq using ha
    have huval (i : Fin 7) : ¬5 ∣ (u i).val := by
      apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega : 0 < r - 1)).mp
      simpa using hu i
    let b : Fin 7 → ℕ := fun i =>
      if 5 ∣ (S i).val then (S i).val / 5 else 5 * (S i).val
    have hdiv : 5 ^ (r - 1) ∣ ∑ i, (u i).val ^ 2 * b i := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
      have hb (i : Fin 7) : (b i : ZMod (5 ^ (r - 1))) = T i := by
        dsimp [b, T]
        split <;> simp
      simpa only [hb, ← heq] using hsum
    let w : Fin 7 → ZMod (5 ^ r) := fun i =>
      if 5 ∣ (S i).val then ((u i).val : ZMod _) ^ 2 else
        (5 * ((u i).val : ZMod _)) ^ 2
    have hw (i : Fin 7) : w i ∈ squareSet (5 ^ r) := by
      have hunit : IsUnit ((u i).val : ZMod (5 ^ r)) :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr (huval i)
      dsimp [w]
      split
      · exact ⟨(hunit.pow 2).ne_zero, _, rfl⟩
      · refine ⟨?_, _, rfl⟩
        intro hz
        have hd : 5 ^ r ∣ 25 * (u i).val ^ 2 := by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          norm_num [Nat.cast_mul, Nat.cast_pow, mul_pow] at hz ⊢
          exact hz
        have hd' : 25 * 5 ∣ 25 * (u i).val ^ 2 :=
          (pow_dvd_pow 5 (by omega : 3 ≤ r)).trans hd
        exact huval i (hp.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left (by decide) hd'))
    have hwSum : ∑ i, w i * S i = 0 := by
      have heqSum : ∑ i, w i * S i =
          ((5 * ∑ i, (u i).val ^ 2 * b i : ℕ) : ZMod (5 ^ r)) := by
        simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← ZMod.natCast_zmod_val (S i)]
        dsimp [w, b]
        split
        · rename_i hd
          conv_lhs => rw [← Nat.mul_div_cancel' hd, Nat.cast_mul]
          ring
        · push_cast
          ring
      rw [heqSum, ZMod.natCast_eq_zero_iff]
      have hmod : 5 ^ r = 5 * 5 ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
      rw [hmod]
      exact Nat.mul_dvd_mul_left 5 hdiv
    exact ⟨Finset.univ, Finset.univ_nonempty, ⟨0, 6, by ext i; simp; omega⟩,
      w, fun i _ => hw i, by simpa using hwSum⟩

/-- **Square-weighted consecutive constant of squares divisible by 625 is at most seven.** Let
$n \ge 2$ be a perfect square with $5^4 \mid n$. Write $S(n)$ for the set of nonzero squares in
$\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$ and $C_{S(n)}$ for the $S(n)$-weighted consecutive constant
of $\mathbb{Z}_n$. Then $C_{S(n)} \le 7$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Corollary 38. -/
public theorem weightedConsecutiveConstant_squareSet_square_divisible_fiveFourth
    (n : ℕ) (hn : 2 ≤ n) (hnSquare : IsSquare n) (hdiv : 5 ^ 4 ∣ n) :
    weightedConsecutiveConstant n (squareSet n) ≤ 7 := by
  have hp : Nat.Prime 5 := by decide
  have hrEven : Even (n.factorization 5) :=
    (Nat.isSquare_iff_even_factorization.mp hnSquare) 5 hp
  have hrFour : 4 ≤ n.factorization 5 :=
    (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hdiv
  have hpn : 5 ∣ n := (dvd_pow_self 5 (by decide : 4 ≠ 0)).trans hdiv
  refine (weightedConsecutiveConstant_squareSet_le_primePower
    n 5 (n.factorization 5) hn hp hpn rfl).trans ?_
  apply Nat.sInf_le
  exact mem_weightedConsecutiveDefiningSet.mpr
    ⟨by decide, squareWeightedBlock_seven_fivePower _ hrEven hrFour⟩

end MetaMathlibExt
