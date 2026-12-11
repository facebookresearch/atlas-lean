/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum
import MathlibExt.NumberTheory.QuadraticResidueWeightedZeroSumConstants
import MathlibExt.Combinatorics.Additive.UnitSquareConsecutiveTwentyFive
import MathlibExt.NumberTheory.UnitSquareThreeSumset


/-!
# Consecutive square-weighted constants of odd squares

For every odd perfect square `n ≥ 2`, the consecutive zero-sum constant with nonzero
square weights is at most nine. Reduce to a prime power with positive even exponent and
then to unit-square weights modulo `p²`. For `p = 3`, the unweighted consecutive constant
of `ZMod 9` is nine, and the weight one is a unit square. For `p = 5`, use
`weightedConsecutiveConstant_unitSquares_twentyFive`, the known constant nine modulo 25.
For `p ≥ 7`, at least three unit entries force a zero sum on the whole sequence. With
fewer than three units, one of three disjoint consecutive triples consists of nonunits.
Divide that triple by `p`, apply the prime-modulus quadratic-residue consecutive constant
three, and lift the resulting block back modulo `p²`.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, Theorem 31.
-/

namespace MetaMathlibExt

private theorem nonunit_triple_has_unitSquare_block (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (S : Fin 3 → ZMod (p ^ 2)) (hS : ∀ i, ¬ IsUnit (S i)) :
    HasConsecutiveWeightedZeroSumSubseq (unitSquareSet (p ^ 2)) S := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hdiv (i : Fin 3) : p ∣ (S i).val := by
    by_contra h
    apply hS i
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr h
  let T (i : Fin 3) : ZMod p := (S i).val / p
  obtain ⟨s, t, hst, b, hb, hz⟩ :=
    (quadratic_residue_weighted_zero_sum_constants p hp hp2).1.1.2 T
  let u (i : Fin 3) : ZMod p := if hi : i ∈ Finset.Icc s t then
    Classical.choose (hb i hi) else 1
  have hu (i : Fin 3) : IsUnit (u i) := by
    dsimp only [u]
    split
    · exact (Classical.choose_spec (hb i ‹_›)).1
    · exact isUnit_one
  have hub (i : Fin 3) (hi : i ∈ Finset.Icc s t) : u i ^ 2 = b i := by
    simpa only [u, dite_eq_left hi] using (Classical.choose_spec (hb i hi)).2
  let a (i : Fin 3) : ZMod (p ^ 2) := ((u i).val : ZMod (p ^ 2)) ^ 2
  have ha (i : Fin 3) : a i ∈ unitSquareSet (p ^ 2) := by
    refine mem_unitSquareSet_iff.mpr ⟨(u i).val, ?_, rfl⟩
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
    intro hd
    exact (hu i).ne_zero (by
      simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ p).mpr hd)
  let N : ℕ := ∑ i ∈ Finset.Icc s t, (u i).val ^ 2 * ((S i).val / p)
  have hN : p ∣ N := by
    apply (ZMod.natCast_eq_zero_iff N p).mp
    change (↑(∑ i ∈ Finset.Icc s t, (u i).val ^ 2 * ((S i).val / p)) : ZMod p) = 0
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
    calc
      ∑ i ∈ Finset.Icc s t, u i ^ 2 * (↑((S i).val / p) : ZMod p) =
          ∑ i ∈ Finset.Icc s t, b i * T i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hub i hi]
      _ = 0 := hz
  have hSN (i : Fin 3) :
      S i = (p : ZMod (p ^ 2)) * ((S i).val / p : ℕ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (hdiv i), ZMod.natCast_zmod_val]
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨s, t, hst, a, fun i _ => ha i, ?_⟩
  calc
    ∑ i ∈ Finset.Icc s t, a i * S i = (p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) := by
      simp only [N, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [hSN i]
      dsimp only [a]
      rw [mul_left_comm]
    _ = 0 := by
      rw [← Nat.cast_mul]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (by
        simpa only [pow_two] using Nat.mul_dvd_mul_left p hN)

private theorem nine_mem_unitSquare_primeSquare (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    9 ∈ weightedConsecutiveDefiningSet (p ^ 2) (unitSquareSet (p ^ 2)) := by
  classical
  refine mem_weightedConsecutiveDefiningSet.mpr ⟨by decide, fun S => ?_⟩
  by_cases h : 3 ≤ (Finset.univ.filter fun i => IsUnit (S i)).card
  · obtain ⟨a, ha, hz⟩ := unit_square_weighted_zero_sum_prime_power p 2 9 hp h7 S h
    refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨⊥, ⊤, bot_le, a, ?_, ?_⟩
    · intro i _
      obtain ⟨u, hu, he⟩ := ha i
      exact mem_unitSquareSet_iff.mpr ⟨u, hu, he.symm⟩
    · simpa only [Finset.Icc_bot_top] using hz
  · have htriple : ∃ b : Fin 3, ∀ i : Fin 3,
        ¬ IsUnit (S ⟨3 * b.val + i.val, by omega⟩) := by
      by_contra! htriple
      choose f hf using htriple
      let e (b : Fin 3) : ↥(Finset.univ.filter fun i => IsUnit (S i)) :=
        ⟨⟨3 * b.val + (f b).val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf b⟩⟩
      have he : Function.Injective e := by
        intro b c hbc
        have hv := congrArg (fun i => i.val.val) hbc
        dsimp only [e] at hv
        apply Fin.ext
        omega
      have hc := Fintype.card_le_of_injective e he
      exact h (by simpa only [Fintype.card_fin, Fintype.card_coe] using hc)
    obtain ⟨b, hb⟩ := htriple
    let e : Fin 3 ↪ Fin 9 := (Fin.natAddEmb (3 * b.val)).trans
      (Fin.castLEEmb (by omega : 3 * b.val + 3 ≤ 9))
    have hmap (s t : Fin 3) :
        (Finset.Icc s t).map e = Finset.Icc (e s) (e t) := by
      dsimp only [e]
      rw [← Finset.map_map, Fin.map_natAddEmb_Icc, Fin.map_castLEEmb_Icc]
      rfl
    obtain ⟨s, t, hst, a, ha, hz⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp
      (nonunit_triple_has_unitSquare_block p hp (by omega) (fun i => S (e i)) hb)
    let w : Fin 9 → ZMod (p ^ 2) := Function.extend e a (fun _ => 1)
    have hw (i : Fin 3) : w (e i) = a i := e.injective.extend_apply a _ i
    have hle : e s ≤ e t := by
      change 3 * b.val + s.val ≤ 3 * b.val + t.val
      exact Nat.add_le_add_left hst _
    refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨e s, e t, hle, w, ?_, ?_⟩
    · intro i hi
      rw [← hmap] at hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      simpa only [hw] using ha j hj
    · rw [← hmap, Finset.sum_map]
      simpa only [hw] using hz

/-- **Consecutive square-weighted constant of an odd square is at most nine.** For every odd
natural number $n \ge 2$ that is a perfect square, the consecutive $S(n)$-weighted zero-sum
constant satisfies $C_{S(n)} \le 9$, where $S(n)$ is the set of nonzero squares of
$\mathbb{Z}/n\mathbb{Z}$.

The hypothesis $n \ge 2$ is the paper's standing convention.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 31. -/
public theorem weightedConsecutiveConstant_squareSet_oddSquare_le_nine (n : ℕ)
    (hn : 2 ≤ n) (hnOdd : Odd n) (hsquare : IsSquare n) :
    weightedConsecutiveConstant n (squareSet n) ≤ 9
    := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hnOdd) (even_iff_two_dvd.mpr hpn)
  have hr : 0 < n.factorization p := hp.factorization_pos_of_dvd (by omega) hpn
  have heven : Even (n.factorization p) := Nat.isSquare_iff_even_factorization.mp hsquare p hp
  apply (weightedConsecutiveConstant_squareSet_le_primePower n p (n.factorization p)
    hn hp hpn rfl).trans
  apply (squareSet_constants_le_unitSquares_modSquare p (n.factorization p)
    hp.two_le hr.ne' heven).2.trans
  by_cases hp3 : p = 3
  · subst p
    apply Nat.sInf_le
    refine mem_weightedConsecutiveDefiningSet.mpr ⟨by decide, fun S => ?_⟩
    have h := (consecutive_constant_eq_card (ZMod 9)).1
    rw [ZMod.card] at h
    obtain ⟨s, t, hst, a, ha, hz⟩ := h.2 S
    refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
      ⟨s, t, hst, fun _ => 1, fun _ _ => mem_unitSquareSet_iff.mpr
        ⟨1, isUnit_one, by simp⟩, ?_⟩
    calc
      ∑ i ∈ Finset.Icc s t, (1 : ZMod 9) * S i = ∑ i ∈ Finset.Icc s t, a i • S i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Set.mem_singleton_iff.mp (ha i hi), one_zsmul, one_mul]
      _ = 0 := hz
  · by_cases hp5 : p = 5
    · subst p
      exact (weightedConsecutiveConstant_unitSquares_twentyFive).2.le
    · have h7 : 7 ≤ p := by
        obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
        have hpge := hp.two_le
        omega
      exact Nat.sInf_le (nine_mem_unitSquare_primeSquare p hp h7)

end MetaMathlibExt
