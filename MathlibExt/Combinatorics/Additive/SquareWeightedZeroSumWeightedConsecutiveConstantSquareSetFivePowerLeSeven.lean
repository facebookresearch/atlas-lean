/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumFivePower

/-!
# Square-weighted consecutive constant for even powers of five

For even `r ≥ 4`, every seven-term sequence modulo `5 ^ r` has a consecutive
zero sum with nonzero square weights, so its weighted consecutive constant
is at most seven. A term divisible by 25 gives a singleton; otherwise the
four-unit zero-sum theorem applies either directly or after scaling units
and dividing nonunits by five.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, Theorem 37.
-/

namespace MetaMathlibExt

private theorem squareWeightedBlock_seven_fivePower (r : ℕ) (hrEven : Even r)
    (hrFour : 4 ≤ r) (S : Fin 7 → ZMod (5 ^ r)) :
    HasConsecutiveWeightedZeroSumSubseq (squareSet (5 ^ r)) S := by
  classical
  have hp : Nat.Prime 5 := by decide
  have : Nontrivial (ZMod (5 ^ r)) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ hp.one_lt (by omega)).ne'
  have hpSq : (5 : ZMod (5 ^ r)) ^ 2 ≠ 0 := by
    have h : ((5 ^ 2 : ℕ) : ZMod (5 ^ r)) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _)
        (Nat.pow_lt_pow_right hp.one_lt (by omega))
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  by_cases hzero : ∃ i, 5 ^ 2 ∣ (S i).val
  · obtain ⟨i, hi⟩ := hzero
    obtain ⟨j, hj⟩ := hrEven
    let c : ZMod (5 ^ r) := (5 ^ (r - 2) : ℕ)
    have hc : c ∈ squareSet (5 ^ r) := by
      refine ⟨?_, (5 : ZMod (5 ^ r)) ^ (j - 1), ?_⟩
      · change ((5 ^ (r - 2) : ℕ) : ZMod (5 ^ r)) ≠ 0
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _)
          (Nat.pow_lt_pow_right hp.one_lt (by omega))
      · dsimp only [c]
        rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
        congr 1
        omega
    have hsum : c * S i = 0 := by
      let : NeZero (5 ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
      rw [← ZMod.natCast_zmod_val (S i), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have hmul := Nat.mul_dvd_mul_left (5 ^ (r - 2)) hi
      simpa only [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)] using hmul
    exact hasConsecutiveWeightedZeroSumSubseq_iff.mpr
      ⟨i, i, le_rfl, fun _ => c, fun _ _ => hc, by simpa using hsum⟩
  have hzero' (i : Fin 7) : ¬ 5 ^ 2 ∣ (S i).val := fun hi => hzero ⟨i, hi⟩
  have hfull : HasWeightedZeroSum (squareSet (5 ^ r)) S := by
    by_cases hunit : 4 ≤ (Finset.univ.filter fun i => IsUnit (S i)).card
    · obtain ⟨w, hw, hsum⟩ := unitSquareWeightedZeroSum_modFivePower_of_four_units r 7
        (by omega) S ⟨Finset.univ.filter fun i => IsUnit (S i), hunit,
          fun i hi => (Finset.mem_filter.mp hi).2⟩
      refine ⟨w, fun i => ?_, hsum⟩
      obtain ⟨u, hu, he⟩ := hw i
      exact ⟨he ▸ (hu.pow 2).ne_zero, u, he⟩
    have hdiv (i : Fin 7) (hi : ¬ IsUnit (S i)) : 5 ∣ (S i).val := by
      let : NeZero (5 ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
      by_contra h
      apply hi
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega : 0 < r)).mpr h
    let T (i : Fin 7) : ZMod (5 ^ r) :=
      if IsUnit (S i) then (5 : ZMod (5 ^ r)) * S i else ((S i).val / 5 : ℕ)
    have hT (i : Fin 7) (hi : ¬ IsUnit (S i)) : IsUnit (T i) := by
      dsimp only [T]
      rw [ite_eq_right hi]
      apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega : 0 < r)).mpr
      intro hd
      apply hzero' i
      simpa only [pow_two, Nat.mul_div_cancel' (hdiv i hi)] using
        Nat.mul_dvd_mul_left 5 hd
    have hcard : 4 ≤ (Finset.univ.filter fun i => IsUnit (T i)).card := by
      have hcount := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7)))
        (fun i => IsUnit (S i))
      have hsub : (Finset.univ.filter fun i => ¬ IsUnit (S i)) ⊆
          Finset.univ.filter fun i => IsUnit (T i) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT i (Finset.mem_filter.mp hi).2⟩
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hcount
      omega
    obtain ⟨w, hw, hsum⟩ := unitSquareWeightedZeroSum_modFivePower_of_four_units r 7
      (by omega) T ⟨Finset.univ.filter fun i => IsUnit (T i), hcard,
        fun i hi => (Finset.mem_filter.mp hi).2⟩
    let a (i : Fin 7) : ZMod (5 ^ r) :=
      if IsUnit (S i) then (5 : ZMod (5 ^ r)) ^ 2 * w i else w i
    have ha (i : Fin 7) : a i ∈ squareSet (5 ^ r) := by
      obtain ⟨u, hu, he⟩ := hw i
      dsimp only [a]
      rw [he]
      split_ifs with hi
      · exact ⟨fun h => hpSq ((hu.pow 2).mul_left_eq_zero.mp h),
          (5 : ZMod (5 ^ r)) * u, by rw [mul_pow]⟩
      · exact ⟨(hu.pow 2).ne_zero, u, rfl⟩
    have hrel (i : Fin 7) : a i * S i = (5 : ZMod (5 ^ r)) * (w i * T i) := by
      let : NeZero (5 ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
      by_cases hi : IsUnit (S i)
      · simp only [a, T, ite_eq_left hi, pow_two]
        ac_rfl
      · simp only [a, T, ite_eq_right hi]
        rw [← mul_assoc, mul_comm (5 : ZMod (5 ^ r)) (w i), mul_assoc,
          show (5 : ZMod (5 ^ r)) = (5 : ℕ) from rfl,
          ← Nat.cast_mul, Nat.mul_div_cancel' (hdiv i hi), ZMod.natCast_zmod_val]
    refine ⟨a, ha, ?_⟩
    simp only [hrel, ← Finset.mul_sum, hsum, mul_zero]
  obtain ⟨a, ha, hsum⟩ := hfull
  exact hasConsecutiveWeightedZeroSumSubseq_iff.mpr
    ⟨0, 6, by decide, a, fun i _ => ha i, by
      simpa only [show Finset.Icc (0 : Fin 7) 6 = Finset.univ from by decide] using hsum⟩

/-- **Square-weighted consecutive constant of $5^r$ for even $r \ge 4$ is at most seven.** Let
$r \ge 4$ be an even natural number. Write $S(5^r)$ for the set of nonzero squares in
$\mathbb{Z}_{5^r} = \mathbb{Z}/5^r\mathbb{Z}$ and $C_{S(5^r)}$ for the $S(5^r)$-weighted consecutive
constant of $\mathbb{Z}_{5^r}$. Then $C_{S(5^r)} \le 7$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 37. -/
public theorem weightedConsecutiveConstant_squareSet_fivePower_le_seven (r : ℕ)
    (hrEven : Even r) (hrFour : 4 ≤ r) :
    weightedConsecutiveConstant (5 ^ r) (squareSet (5 ^ r)) ≤ 7
    := by
  apply Nat.sInf_le
  exact mem_weightedConsecutiveDefiningSet.mpr
    ⟨by decide, squareWeightedBlock_seven_fivePower r hrEven hrFour⟩

end MetaMathlibExt
