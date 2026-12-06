/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.NumberTheory.QuadraticResidueWeightedZeroSumConstants
import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.SuccPred.ENat
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumTwoPower
import MathlibExt.Combinatorics.Additive.SquareWeightedDavenportOddSquareLowerBound


/-!
# Square-weighted constants of nonsquares with even two-adic valuation

For a nonsquare modulus at least two with even two-adic valuation, both square-weighted
zero-sum constants equal three. The prime quadratic-residue result and the whole-sequence
lifting results give a consecutive forcing length of three. When `n` is odd, the odd-modulus
Davenport lower bound applies directly. Otherwise, a free pair on the odd component, combined
with the two-power obstruction through the Chinese remainder theorem, gives the Davenport
lower bound.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, Corollary 22.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem three_forces_square_block (n p : ℕ) (hn : 2 ≤ n) (hp : p.Prime)
    (hpn : p ∣ n) (hp2 : p ≠ 2) (hr : Odd (n.factorization p)) :
    3 ∈ weightedConsecutiveDefiningSet n (squareSet n) := by
  classical
  let r := n.factorization p
  have : NeZero n := ⟨by omega⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨by decide, fun S => ?_⟩
  obtain ⟨s, t, hst, b, hb, hsum⟩ :=
    (quadratic_residue_weighted_zero_sum_constants p hp hp2).1.1.2
      (fun i => (ZMod.cast (ZMod.cast (S i) : ZMod (p ^ r)) : ZMod p))
  let J := Finset.Icc s t
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hb' (i : Fin (Fintype.card J)) : b (e i) ∈ squareSet p := by
    obtain ⟨u, hu, he⟩ := hb (e i) (e i).property
    exact ⟨he ▸ (hu.pow 2).ne_zero, u, he.symm⟩
  have hz : ∑ i, b (e i) *
      (ZMod.cast (ZMod.cast (S (e i)) : ZMod (p ^ r)) : ZMod p) = 0 := by
    exact ((e.sum_comp (fun j : J => b j *
      (ZMod.cast (ZMod.cast (S j) : ZMod (p ^ r)) : ZMod p))).trans
      (Finset.sum_coe_sort J (fun i => b i *
        (ZMod.cast (ZMod.cast (S i) : ZMod (p ^ r)) : ZMod p)))).trans hsum
  obtain ⟨a, ha, hz'⟩ := squareWeightedZeroSum_of_primePower_reduction n p r _ hn hp hpn rfl
    (fun i => S (e i))
    (squareWeightedZeroSum_of_reduction_oddPower p r _ hp.two_le hr
      (fun i => (ZMod.cast (S (e i)) : ZMod (p ^ r))) ⟨fun i => b (e i), hb', hz⟩)
  let w (i : Fin 3) : ZMod n := if h : i ∈ J then a (e.symm ⟨i, h⟩) else 0
  have hw (i : Fin (Fintype.card J)) : w (e i) = a i := by simp [w]
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨s, t, hst, w, ?_, ?_⟩
  · intro i hi
    have hi' : i ∈ J := hi
    simpa [w, hi'] using ha (e.symm ⟨i, hi'⟩)
  · change (∑ i ∈ J, w i * S i) = 0
    have heq := (e.sum_comp (fun j : J => w j * S j)).trans
      (Finset.sum_coe_sort J (fun i => w i * S i))
    rw [← heq]
    simpa only [hw] using hz'

private theorem davenport_le_block_length (n k : ℕ) (hn : 2 ≤ n)
    (hk : k ∈ weightedConsecutiveDefiningSet n (squareSet n)) :
    weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) ≤ k := by
  let : NeZero n := ⟨by omega⟩
  apply weightedDavenport_le
  intro S hS
  subst k
  obtain ⟨J, hJ, _, w, hw, hz⟩ := hk.2 S.get
  exact not_isWeightedZeroSumFree_iff_exists_zmod_weights.mpr ⟨J, hJ, w, hw, hz⟩

private theorem exists_odd_factor (n : ℕ) (hns : ¬IsSquare n)
    (he : Even (n.factorization 2)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ Odd (n.factorization p) := by
  rw [Nat.isSquare_iff_even_factorization] at hns
  push Not at hns
  obtain ⟨p, hpPrime, hp⟩ := hns
  have hpos : 0 < n.factorization p := hp.pos
  refine ⟨p, hpPrime, Nat.dvd_of_factorization_pos hpos.ne', ?_, hp⟩
  intro h
  exact (Nat.not_even_iff_odd.mpr hp) (by simpa [h] using he)

private theorem lowerBound_twoPower_times_odd (r m : ℕ) (hr : r ≠ 0) (he : Even r)
    (hm : Odd m) :
    3 ≤ weightedDavenport (zmodWeightReps (squareSet (2 ^ r * m))) (ZMod (2 ^ r * m)) := by
  classical
  have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
  have : NeZero m := ⟨hm0⟩
  have : NeZero (2 ^ r) := ⟨pow_ne_zero _ (by decide)⟩
  have : NeZero (2 ^ r * m) := ⟨mul_ne_zero (pow_ne_zero _ (by decide)) hm0⟩
  have hco : (2 ^ r).Coprime m :=
    ((Nat.coprime_two_left).mpr hm).pow_left r
  let e := ZMod.chineseRemainder hco
  let f : ZMod (2 ^ r * m) →+* ZMod m := (RingHom.snd _ _).comp e.toRingHom
  let g : ZMod (2 ^ r * m) →+* ZMod (2 ^ r) := (RingHom.fst _ _).comp e.toRingHom
  have hpair : ∃ T : Fin 2 → ZMod m,
      ∀ (J : Finset (Fin 2)) (w : Fin 2 → ZMod m),
        (∀ i ∈ J, w i = 0 ∨ w i ∈ squareSet m) →
        (∑ i ∈ J, w i * T i = 0) → ∀ i ∈ J, w i = 0 := by
    by_cases hm1 : m = 1
    · subst m
      exact ⟨fun _ => 0, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
    have hm2 : 2 ≤ m := by omega
    have hex : ∃ L : List (ZMod m), L.length = 2 ∧
        IsWeightedZeroSumFree (zmodWeightReps (squareSet m)) L := by
      by_contra h
      push Not at h
      have hu := weightedDavenport_le h
      have hl := weightedDavenport_squareSet_odd_lowerBound m hm2 hm
      have : (3 : ℕ∞) ≤ 2 := hl.trans hu
      exact (by decide : ¬(3 : ℕ∞) ≤ 2) this
    obtain ⟨L, hL, hfree⟩ := hex
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hL
    refine ⟨([a, b] : List (ZMod m)).get, fun J w hw hz i hi => ?_⟩
    by_contra hwi
    let I := J.filter fun j => w j ≠ 0
    apply (not_isWeightedZeroSumFree_iff_exists_zmod_weights.mpr ?_) hfree
    refine ⟨I, ⟨i, by simp [I, hi, hwi]⟩, w, ?_, ?_⟩
    · intro j hj
      exact (hw j (Finset.mem_filter.mp hj).1).resolve_left (Finset.mem_filter.mp hj).2
    · rw [← hz]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hjI
      have hzero : w j = 0 := by simpa [I, hj] using hjI
      simp [hzero]
  obtain ⟨T, hT⟩ := hpair
  let S (i : Fin 2) : ZMod (2 ^ r * m) := e.symm (1, T i)
  have hf (i : Fin 2) : f (S i) = T i := by simp [f, S]
  have hg (i : Fin 2) : g (S i) = 1 := by simp [g, S]
  have hget (i : Fin 2) : ([S 0, S 1] : List (ZMod (2 ^ r * m))).get i = S i := by
    fin_cases i <;> rfl
  have hfree : IsWeightedZeroSumFree (zmodWeightReps (squareSet (2 ^ r * m))) [S 0, S 1] := by
    by_contra h
    obtain ⟨J, hJ, w, hw, hz⟩ := not_isWeightedZeroSumFree_iff_exists_zmod_weights.mp h
    change Finset (Fin 2) at J
    change Fin 2 → ZMod (2 ^ r * m) at w
    simp only [hget] at hz
    have hfw : ∀ i ∈ J, f (w i) = 0 := by
      apply hT J (fun i => f (w i))
      · intro i hi
        by_cases hzero : f (w i) = 0
        · exact Or.inl hzero
        · obtain ⟨_, u, hu⟩ := hw i hi
          exact Or.inr ⟨hzero, f u, by rw [hu, map_pow]⟩
      · have h := congrArg f hz
        simp only [map_sum, map_mul, map_zero, hf] at h
        convert h using 1
    obtain ⟨i, hi⟩ := hJ
    have hgw : g (w i) ≠ 0 := by
      intro hg0
      apply (hw i hi).1
      apply e.injective
      apply Prod.ext
      · exact hg0.trans (map_zero g).symm
      · exact (hfw i hi).trans (map_zero f).symm
    let I := J.filter fun j => g (w j) ≠ 0
    let b : Fin 3 → ZMod (2 ^ r) := Fin.lastCases 0 (fun j => g (w j))
    have hsum : ∑ j ∈ I, g (w j) = 0 := by
      have hz' : ∑ j ∈ J, g (w j) = 0 := by
        have h := congrArg g hz
        simp only [map_sum, map_mul, map_zero, hg, mul_one] at h
        convert h using 1
      rw [← hz']
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hjI
      simpa [I, hj] using hjI
    have h4 : 4 ∣ 2 ^ r := by
      change 2 ^ 2 ∣ 2 ^ r
      exact pow_dvd_pow 2 (show 2 ≤ r by obtain ⟨k, hk⟩ := he; omega)
    apply no_squareWeightedSubseq_three_units_twoPower r hr he (fun _ => 1)
      (fun _ => isUnit_one) (fun _ => ZMod.cast_one h4)
    refine ⟨I.map Fin.castSuccEmb, ?_, b, ?_, ?_⟩
    · exact (Finset.Nonempty.map ⟨i, by simp [I, hi, hgw]⟩)
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨hkJ, hk0⟩ := Finset.mem_filter.mp hk
      obtain ⟨_, u, hu⟩ := hw k hkJ
      simpa [b] using (show g (w k) ∈ squareSet (2 ^ r) from ⟨hk0, g u, by rw [hu, map_pow]⟩)
    · simpa [b, Finset.sum_map] using hsum
  have hl := lt_weightedDavenport hfree
  change (2 : ℕ∞) < _ at hl
  exact (ENat.add_one_le_iff (by decide : (2 : ℕ∞) ≠ ⊤)).mpr hl

/-- **Square-weighted constants of nonsquares with even $2$-adic valuation.** Let $n \ge 2$ be a
natural number that is not a perfect square and whose $2$-adic valuation $v_2(n)$ is even
(possibly zero), and let $S(n)$ be the set of nonzero squares in $\mathbb{Z}_n$. Then the
$S(n)$-weighted Davenport constant of $\mathbb{Z}_n$, with weights the representatives in
$\{0, \dots, n - 1\}$ of the elements of $S(n)$, equals $3$. Moreover, some positive length $k$
forces every sequence of length $k$ in $\mathbb{Z}_n$ to have a non-empty consecutive
$S(n)$-weighted zero-sum subsequence, and the least such length, the consecutive constant
$C_{S(n)}$, equals $3$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Corollary 22. -/
public theorem squareSet_constants_nonsquare_even_twoValuation (n : ℕ)
    (hn : 2 ≤ n) (hnotSquare : ¬IsSquare n)
    (hvalEven : Even (n.factorization 2)) :
    (weightedConsecutiveDefiningSet n (squareSet n)).Nonempty ∧
      weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) = 3 ∧
      weightedConsecutiveConstant n (squareSet n) = 3
    := by
  obtain ⟨p, hp, hpn, hp2, hr⟩ := exists_odd_factor n hnotSquare hvalEven
  have h3 := three_forces_square_block n p hn hp hpn hp2 hr
  have hl : 3 ≤ weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) := by
    have hm : Odd (n / 2 ^ n.factorization 2) :=
      Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega : n ≠ 0))
    by_cases hv : n.factorization 2 = 0
    · have hnOdd : Odd n := by simpa [hv] using hm
      exact weightedDavenport_squareSet_odd_lowerBound n hn hnOdd
    · have hprod : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
        Nat.ordProj_mul_ordCompl_eq_self n 2
      have hbound := lowerBound_twoPower_times_odd (n.factorization 2)
        (n / 2 ^ n.factorization 2) hv hvalEven hm
      rw [hprod] at hbound
      exact hbound
  refine ⟨⟨3, h3⟩, le_antisymm (davenport_le_block_length n 3 hn h3) hl, ?_⟩
  apply (weightedConsecutiveConstant_eq_iff_isLeast (by decide : 0 < 3)).mpr
  refine ⟨h3, fun k hk => ?_⟩
  exact ENat.natCast_le_natCast.mp (hl.trans (davenport_le_block_length n k hn hk))

end

end MetaMathlibExt
