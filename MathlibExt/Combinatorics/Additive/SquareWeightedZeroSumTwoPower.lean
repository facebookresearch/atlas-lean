/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.Combinatorics.Additive.SquareSetPrimePowerCount
import MathlibExt.Combinatorics.Additive.SquareWeightedDavenportOddSquareLowerBound
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Square-weighted zero-sum obstructions for even squares

For a positive even exponent $r$, three units modulo $2^r$ that all reduce to $1$ modulo $4$
have no nonempty subsequence with a zero sum weighted by nonzero squares.

For an even perfect square $n \ge 2$, the square-weighted Davenport constant is at least four.
Use the Chinese remainder theorem to prescribe a three-term obstruction modulo each prime
square dividing $n$. In any alleged zero sum, some weight survives in a prime-power component;
keeping only the weights that survive gives a zero sum in that component.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, pp. 1–16, Lemma 10 (pp. 5–6) and Theorem 12 (p. 7),
  using Lemma 4 (p. 3) and Lemma 11 (pp. 6–7).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Paul2/paul2.pdf
* Santanu Mondal, Krishnendu Paul and Shameek Paul, *Extremal sequences for a weighted zero-sum
  constant*, INTEGERS 22 (2022), Article A93, pp. 1–16, Corollary 2 (p. 4) and Lemma 7 (p. 11),
  cited for the odd-prime pair. We use `exists_pair_units_avoiding_prime_squareWeights` from
  `MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum`.
* The prime-power decomposition is reused from `squareSet_primePower_decomposition` in
  `MathlibExt.Combinatorics.Additive.SquareSetPrimePowerCount`, and the odd-prime obstruction
  from `no_squareWeightedSubseq_pair_and_prime_of_reduction` in
  `MathlibExt.Combinatorics.Additive.SquareWeightedDavenportOddSquareLowerBound`.
-/

namespace MetaMathlibExt

open scoped Pointwise

-- Keep the source's unit hypothesis even though the reduction hypothesis suffices.
set_option linter.unusedVariables false in
/-- **Square-weighted zero-sum free unit triples modulo even powers of two.** Let $r$ be a nonzero
even natural number, and let $x_1, x_2, x_3$ be units of $\mathbb{Z}_{2^r}$ that are each
congruent to $1$ modulo $4$. Write $S(2^r)$ for the set of nonzero squares in $\mathbb{Z}_{2^r}$.
Then $(x_1, x_2, x_3)$ has no $S(2^r)$-weighted zero-sum subsequence: there are no non-empty set
$J$ of indices and weights $a_j \in S(2^r)$ for $j \in J$ with $\sum_{j \in J} a_j x_j = 0$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Lemma 10. -/
public theorem no_squareWeightedSubseq_three_units_twoPower (r : ℕ)
    (hr0 : r ≠ 0) (hrEven : Even r) (S : Fin 3 → ZMod (2 ^ r))
    (hunit : ∀ i, IsUnit (S i))
    (hred : ∀ i, (ZMod.cast (S i) : ZMod 4) = 1) :
    ¬HasWeightedZeroSumSubseq (squareSet (2 ^ r)) S := by
  classical
  have hr := Nat.pos_of_ne_zero hr0
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  intro hsum
  obtain ⟨J, hJ, a, ha, hsum⟩ := hasWeightedZeroSumSubseq_iff.mp hsum
  have hsquares := (squareSet_primePower_decomposition 2 r Nat.prime_two hr).1
  have hdecomp (i : J) : ∃ (k : ℕ) (u : ZMod (2 ^ r)),
      2 * k < r ∧ IsUnit u ∧ a i = (2 : ZMod (2 ^ r)) ^ (2 * k) * u ^ 2 := by
    have hi := ha i i.property
    rw [hsquares, Set.mem_iUnion] at hi
    obtain ⟨k, hk⟩ := hi
    obtain ⟨_, ⟨u, hu, rfl⟩, hku⟩ := Set.mem_smul_set.mp hk
    exact ⟨k, u, by omega, hu, hku.symm⟩
  choose k u hk hu hw using hdecomp
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image J.attach k (Finset.attach_nonempty_iff.mpr hJ)
  have hle (i : J) : k i₀ ≤ k i := hmin i (Finset.mem_attach J i)
  let B := ∑ i ∈ J.attach, 2 ^ (2 * (k i - k i₀)) * (u i).val ^ 2 * (S i).val
  -- Factor out the least power of two in natural representatives before cancelling.
  have hB : ((2 ^ (2 * k i₀) * B : ℕ) : ZMod (2 ^ r)) = 0 := by
    simp only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum,
      ZMod.natCast_zmod_val, Finset.mul_sum]
    rw [← Finset.sum_attach] at hsum
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
    rw [← mul_assoc, ← mul_assoc, ← pow_add, show 2 * k i₀ + 2 * (k i - k i₀) = 2 * k i by
      have := hle i
      omega, hw i]
  have h4B : 4 ∣ B := by
    have hbound : 2 * k i₀ + 2 ≤ r := by
      obtain ⟨q, hq⟩ := hrEven
      have := hk i₀
      omega
    have hd := (pow_dvd_pow 2 hbound).trans ((ZMod.natCast_eq_zero_iff _ _).mp hB)
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) _) hd
  have hsq (i : J) : ((u i).val : ZMod 4) ^ 2 = 1 := by
    have hodd : Odd (u i).val := by
      apply Nat.not_even_iff_odd.mp
      rw [even_iff_two_dvd]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two hr).mp
        (by simpa only [ZMod.natCast_zmod_val] using hu i)
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm]
    exact Nat.modEq_of_dvd' (Nat.one_le_pow _ _ hodd.pos)
      (dvd_trans (by decide : 4 ∣ 8) (Nat.eight_dvd_sq_sub_one_of_odd hodd))
  -- Modulo four, each minimum contributes one and every other term contributes zero.
  let I := J.attach.filter fun i => k i = k i₀
  have hcount : (B : ZMod 4) = (I.card : ZMod 4) := by
    simp only [B, I, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : k i = k i₀
    · rw [ite_eq_left hi, show k i - k i₀ = 0 by omega, mul_zero, pow_zero, one_mul, hsq i, one_mul]
      simpa only [ZMod.cast_eq_val] using hred i
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show k i - k i₀ ≠ 0 by
        have := hle i
        omega)
      rw [ite_eq_right hi, hd, Nat.mul_succ, pow_add, show (2 : ZMod 4) ^ 2 = 0 by decide,
        mul_zero, zero_mul, zero_mul]
  have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, rfl⟩⟩
  have hcard : I.card ≤ 3 := calc
    _ ≤ J.attach.card := Finset.card_filter_le _ _
    _ = J.card := Finset.card_attach
    _ ≤ 3 := by simpa only [Fintype.card_fin] using J.card_le_univ
  have hd : 4 ∣ I.card := (ZMod.natCast_eq_zero_iff _ _).mp
    (hcount ▸ (ZMod.natCast_eq_zero_iff _ _).mpr h4B)
  exact (by omega : ¬ 4 ≤ I.card) (Nat.le_of_dvd hpos hd)

/-- **An avoiding triple modulo an even square.** If $n \ge 2$ is an even square, there are three
residues modulo $n$ that all reduce to $1$ modulo $4$ and have no nonempty zero-sum subsequence
weighted by nonzero squares. -/
public theorem exists_triple_avoiding_squareWeights_evenSquare (n : ℕ)
    (hn : 2 ≤ n) (heven : Even n) (hsquare : IsSquare n) :
    ∃ S : Fin 3 → ZMod n, (∀ i, (ZMod.cast (S i) : ZMod 4) = 1) ∧
      ¬ HasWeightedZeroSumSubseq (squareSet n) S := by
  classical
  obtain ⟨m, hm⟩ := hsquare
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
  have htwo : 2 ∣ m := by
    rw [hm, even_iff_two_dvd] at heven
    exact (Nat.prime_two.dvd_mul.mp heven).elim id id
  have htwo_mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hm0⟩
  have hpairs (p : ℕ) (hp : p ∈ m.primeFactors) (hp₂ : p ≠ 2) :
      ∃ z : Fin 2 → ZMod (p ^ 2), (∀ j, IsUnit (z j)) ∧
        ¬ HasWeightedZeroSum (squareSet p) (fun j => (ZMod.cast (z j) : ZMod p)) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpodd := hprime.eq_two_or_odd'.resolve_left hp₂
    obtain ⟨u, v, hu, hv, hav⟩ := exists_pair_units_avoiding_prime_squareWeights (p ^ 2)
      (hprime.two_le.trans (Nat.le_self_pow (by decide) _)) hpodd.pow
    refine ⟨![u, v], ?_, fun h => ?_⟩
    · intro j
      fin_cases j <;> assumption
    · exact hav p hprime (dvd_pow_self p two_ne_zero) (h.hasWeightedZeroSumSubseq (by decide))
  choose! z hz using hpairs
  -- Prescribe the triple independently modulo each prime square.
  let residues (p : ℕ) : Fin 3 → ℕ := if p = 2 then fun _ => 1
    else ![(z p 0).val, (z p 1).val, p]
  have hcrt (i : Fin 3) : ∃ t : ℕ, ∀ p ∈ m.primeFactors, t ≡ residues p i [MOD p ^ 2] := by
    obtain ⟨t, ht⟩ := Nat.chineseRemainderOfFinset (fun p => residues p i) (· ^ 2) m.primeFactors
      (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
      (fun p hp q hq hpq => ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _)
    exact ⟨t, ht⟩
  choose t ht using hcrt
  let S (i : Fin 3) : ZMod n := t i
  have hmod {p : ℕ} (hp : p ∈ m.primeFactors) (i : Fin 3) :
      (t i : ZMod (p ^ 2)) = (residues p i : ℕ) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht i p hp)
  have hmod₂ (i : Fin 3) : (t i : ZMod 4) = 1 := by simpa [residues] using hmod htwo_mem i
  have hsq_dvd {d : ℕ} (hd : d ∣ m) : d ^ 2 ∣ n := by
    rw [hm, ← pow_two]
    exact pow_dvd_pow_of_dvd hd 2
  refine ⟨S, fun i => (ZMod.cast_natCast (hsq_dvd htwo) (t i)).trans (hmod₂ i), ?_⟩
  intro hsum
  obtain ⟨J, hJ, w, hw, hsum⟩ := hasWeightedZeroSumSubseq_iff.mp hsum
  obtain ⟨i, hi⟩ := hJ
  obtain ⟨hwi, y, hy⟩ := mem_squareSet_iff.mp (hw i hi)
  let : NeZero n := ⟨by omega⟩
  have hval : w i = ((y.val ^ 2 : ℕ) : ZMod n) := by simpa only [Nat.cast_pow,
    ZMod.natCast_zmod_val] using hy
  have hndvd : ¬m ∣ y.val := by
    intro h
    have hdiv := pow_dvd_pow_of_dvd h 2
    rw [pow_two m, ← hm] at hdiv
    exact hwi (hval.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hdiv))
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hndvd
  push Not at hndvd
  obtain ⟨p, k, hp, hpk, hyk⟩ := hndvd
  have hk : k ≠ 0 := by rintro rfl; exact hyk (by simp)
  have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p hk).trans hpk, hm0⟩
  have hlarge : p ^ (k * 2) ∣ n := by rw [pow_mul]; exact hsq_dvd hpk
  have hsmall : p ^ 2 ∣ p ^ (k * 2) := pow_dvd_pow p (by omega)
  let f := ZMod.castHom hlarge (ZMod (p ^ (k * 2)))
  let T (j : Fin 3) : ZMod (p ^ (k * 2)) := f (S j)
  have hred (j : Fin 3) : (ZMod.cast (T j) : ZMod (p ^ 2)) = (residues p j : ℕ) := by
    dsimp only [T, f, S]
    rw [map_natCast, ZMod.cast_natCast hsmall]
    exact hmod hpm j
  have hav : ¬ HasWeightedZeroSumSubseq (squareSet (p ^ (k * 2))) T := by
    by_cases hp₂ : p = 2
    · subst p
      apply no_squareWeightedSubseq_three_units_twoPower _ (by omega) ⟨k, by omega⟩ T
      · intro j
        change IsUnit (f (t j : ZMod n))
        rw [map_natCast, ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by omega)]
        intro hd
        have heq := congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (hmod₂ j)
        simp only [map_natCast, map_one, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_ne_one]
          at heq
      · intro j
        simpa [residues] using hred j
    · let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
      apply no_squareWeightedSubseq_pair_and_prime_of_reduction _ _ hp (by omega) ⟨k, by omega⟩
        (z p) (hz p hpm hp₂).1 (hz p hpm hp₂).2 T
      intro j
      have hj := hred j
      fin_cases j <;> simpa [residues, hp₂, ZMod.natCast_zmod_val] using hj
  -- The chosen weight survives. Discard exactly the weights killed by `f`.
  apply hav ∘ hasWeightedZeroSumSubseq_iff.mpr
  let I := J.filter fun j => f (w j) ≠ 0
  have hwi' : f (w i) ≠ 0 := by
    rw [hval, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    intro h
    have hy0 : y.val ≠ 0 := fun h => hyk (h ▸ dvd_zero _)
    have hle := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hy0)).mp h
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
    exact hyk ((hp.pow_dvd_iff_le_factorization hy0).mpr (by omega))
  refine ⟨I, ⟨i, Finset.mem_filter.mpr ⟨hi, hwi'⟩⟩, fun j => f (w j), ?_, ?_⟩
  · intro j hj
    obtain ⟨hjJ, hj₀⟩ := Finset.mem_filter.mp hj
    obtain ⟨-, u, hu⟩ := mem_squareSet_iff.mp (hw j hjJ)
    exact mem_squareSet_iff.mpr ⟨hj₀, f u, by simp only [hu, map_pow]⟩
  · have hsum' : ∑ j ∈ J, f (w j) * T j = 0 := by
      simpa only [T, map_sum, map_mul, map_zero] using congrArg f hsum
    rw [← hsum']
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hjI
    have heq : f (w j) = 0 := by simpa [I, hj] using hjI
    simp [heq]

/-- **Square-weighted Davenport constant of even squares is at least four.** Let $n \ge 2$ be an
even perfect square. Write $S(n)$ for the set of nonzero squares in
$\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$ and $D_{S(n)} \in \mathbb{N} \cup \{\infty\}$ for the
weighted Davenport constant of $\mathbb{Z}_n$ with weight set $S(n)$, a weight acting by
multiplication. Then $D_{S(n)} \ge 4$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 12. -/
public theorem weightedDavenport_squareSet_evenSquare_lowerBound (n : ℕ)
    (hn : 2 ≤ n) (heven : Even n) (hsquare : IsSquare n) :
    4 ≤ weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨S, -, hav⟩ := exists_triple_avoiding_squareWeights_evenSquare n hn heven hsquare
  let L := [S 0, S 1, S 2]
  have hfree : IsWeightedZeroSumFree (zmodWeightReps (squareSet n)) L := by
    by_contra h
    obtain ⟨J, hJ, w, hw, hsum⟩ := not_isWeightedZeroSumFree_iff_exists_zmod_weights.mp h
    have hget (i : Fin 3) : L.get i = S i := by fin_cases i <;> rfl
    apply hav ∘ hasWeightedZeroSumSubseq_iff.mpr
    refine ⟨J, hJ, w, hw, ?_⟩
    rw [← hsum]
    exact Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (hget j).symm
  have hlt := lt_weightedDavenport hfree
  change (3 : ℕ∞) < _ at hlt
  exact (ENat.add_one_le_iff (by simp : (3 : ℕ∞) ≠ ⊤)).mpr hlt

end MetaMathlibExt
