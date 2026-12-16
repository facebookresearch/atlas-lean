/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumTwoPower

/-!
# Square-weighted constants of even squares

For an even perfect square $n \ge 2$, the $S(n)$-weighted Davenport constant of $\mathbb{Z}_n$
and the $S(n)$-weighted consecutive constant are both $4$, and the consecutive defining set is
nonempty. The upper bounds pass from $n$ to the full power of two dividing it, then to unit
squares modulo $4$; the lower bounds use the three-term sequence with no square-weighted
zero-sum subsequence.

## Main results

* `MetaMathlibExt.squareSet_constants_evenSquare`: Corollary 16.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, Corollary 16.
-/

namespace MetaMathlibExt

/-- **The modulus forces a consecutive weighted zero sum when one is a weight.** Let $n \ge 1$
and let $A$ be a subset of $\mathbb{Z}_n$ containing $1$. Then $n$ lies in the defining set of
the $A$-weighted consecutive constant: among $n$ terms two equal prefix sums delimit a block with
sum zero, and weighting every term of that block by $1$ turns it into an $A$-weighted zero sum. -/
private theorem mem_weightedConsecutiveDefiningSet_of_one_mem {n : ℕ} [NeZero n]
    {A : Set (ZMod n)} (h₁ : 1 ∈ A) : n ∈ weightedConsecutiveDefiningSet n A := by
  have h := (consecutive_constant_eq_card (ZMod n)).1
  rw [Set.mem_ofPred_eq, ZMod.card] at h
  obtain ⟨hpos, hforce⟩ := h
  refine mem_weightedConsecutiveDefiningSet.mpr ⟨hpos, fun S => ?_⟩
  obtain ⟨s, t, hst, a, ha, hsum⟩ := hforce S
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨s, t, hst, fun _ => 1, ?_, ?_⟩
  · exact fun _ _ => h₁
  · simp only [one_mul]
    exact (Finset.sum_congr rfl fun i hi => by
      rw [Set.mem_singleton_iff.mp (ha i hi), one_zsmul]).symm.trans hsum

/-- **The weighted Davenport constant is at most a consecutive forcing length.** Let $n \ge 1$,
let $A$ be a subset of $\mathbb{Z}_n$ and $k$ a length at which every sequence has a consecutive
$A$-weighted zero-sum block. Then every list of length $k$ has an $A$-weighted zero-sum
subsequence for the representative weights, so the weighted Davenport constant is at most $k$. -/
private theorem weightedDavenport_le_of_mem_definingSet {n k : ℕ} [NeZero n]
    {A : Set (ZMod n)} (h : k ∈ weightedConsecutiveDefiningSet n A) :
    weightedDavenport (zmodWeightReps A) (ZMod n) ≤ k := by
  apply weightedDavenport_le
  intro S hS
  subst hS
  obtain ⟨J, hJ, _, a, ha, hsum⟩ :=
    (mem_weightedConsecutiveDefiningSet.mp h).2 S.get
  exact not_isWeightedZeroSumFree_iff_exists_zmod_weights.mpr ⟨J, hJ, a, ha, hsum⟩

/-- **A consecutive block of a reindexed triple gives a zero-sum subsequence.** Let $S$ be a
three-term sequence modulo $n$ and $e$ an embedding of `Fin k` into `Fin 3`. If the reindexed
sequence has a consecutive square-weighted zero-sum block, then $S$ has a square-weighted
zero-sum subsequence on the image indices, with the block weights extended by zero off the
image; the sum over the image reindexes to the block sum. -/
private theorem hasWeightedZeroSumSubseq_of_consec_reindex {n k : ℕ}
    {S : Fin 3 → ZMod n} {e : Fin k ↪ Fin 3}
    (h : HasConsecutiveWeightedZeroSumSubseq (squareSet n) (fun i => S (e i))) :
    HasWeightedZeroSumSubseq (squareSet n) S := by
  obtain ⟨J, hJ, _, b, hb, hsum⟩ := h
  let w : Fin 3 → ZMod n := fun j => ∑ i ∈ J, if e i = j then b i else 0
  have hterm (i₀ : Fin k) (hi₀ : i₀ ∈ J) : w (e i₀) = b i₀ := by
    change (∑ i ∈ J, if e i = e i₀ then b i else 0) = b i₀
    simp only [e.injective.eq_iff, Finset.sum_ite_eq', ite_eq_left hi₀]
  refine hasWeightedZeroSumSubseq_iff.mpr ⟨J.map e, hJ.map, w, ?_, ?_⟩
  · intro j hj
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_map.mp hj
    rw [hterm i₀ hi₀]
    exact hb i₀ hi₀
  · rw [Finset.sum_map]
    exact (Finset.sum_congr rfl fun i hi => by rw [hterm i hi]).trans hsum

/-- **Square-weighted constants of even squares.** Let $n \ge 2$ be an even perfect square and let
$S(n)$ be the set of nonzero squares in $\mathbb{Z}_n$. Then the $S(n)$-weighted Davenport
constant of $\mathbb{Z}_n$, with weights the representatives in $\{0, \dots, n - 1\}$ of the
elements of $S(n)$, equals $4$. Moreover, some positive length $k$ forces every sequence of
length $k$ in $\mathbb{Z}_n$ to have a non-empty consecutive $S(n)$-weighted zero-sum
subsequence, and the least such length, the consecutive constant $C_{S(n)}$, equals $4$.

Since the infimum of the empty set of natural numbers is $0$, the existence clause makes the
equality $C_{S(n)} = 4$ nonvacuous.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Corollary 16. -/
public theorem squareSet_constants_evenSquare (n : ℕ) (hn : 2 ≤ n)
    (heven : Even n) (hsquare : IsSquare n) :
    (weightedConsecutiveDefiningSet n (squareSet n)).Nonempty ∧
      weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) = 4 ∧
      weightedConsecutiveConstant n (squareSet n) = 4 := by
  have hn0 : n ≠ 0 := by omega
  let : NeZero n := ⟨hn0⟩
  have h1n : 1 < n := by omega
  have h1mem : (1 : ZMod n) ∈ squareSet n :=
    mem_squareSet_iff.mpr
      ⟨fun hzero => h1n.ne' (ZMod.one_eq_zero_iff.mp hzero), 1, (one_pow 2).symm⟩
  have hne : (weightedConsecutiveDefiningSet n (squareSet n)).Nonempty :=
    ⟨n, mem_weightedConsecutiveDefiningSet_of_one_mem h1mem⟩
  have h2n : 2 ∣ n := even_iff_two_dvd.mp heven
  have hr0 : n.factorization 2 ≠ 0 :=
    (Nat.prime_two.factorization_pos_of_dvd hn0 h2n).ne'
  obtain ⟨S, _, hav⟩ := exists_triple_avoiding_squareWeights_evenSquare n hn heven hsquare
  have hsq := hsquare
  obtain ⟨m, hm⟩ := hsq
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    omega
  have hreven : Even (n.factorization 2) := by
    rw [hm, Nat.factorization_mul hm0 hm0, Finsupp.add_apply]
    exact ⟨_, rfl⟩
  have hC4 : weightedConsecutiveConstant n (squareSet n) ≤ 4 := by
    have hle1 := weightedConsecutiveConstant_squareSet_le_primePower n 2
      (n.factorization 2) hn Nat.prime_two h2n rfl
    have hle2 := (squareSet_constants_le_unitSquares_modSquare 2
      (n.factorization 2) le_rfl hr0 hreven).2
    have : NeZero (2 ^ 2) := ⟨by decide⟩
    have h1U : (1 : ZMod (2 ^ 2)) ∈ unitSquareSet (2 ^ 2) :=
      mem_unitSquareSet_iff.mpr ⟨1, isUnit_one, (one_pow 2).symm⟩
    have hmem : 4 ∈ weightedConsecutiveDefiningSet (2 ^ 2) (unitSquareSet (2 ^ 2)) := by
      have h44 : (2 : ℕ) ^ 2 = 4 := by decide
      rw [← h44]
      exact mem_weightedConsecutiveDefiningSet_of_one_mem h1U
    have hle3 : weightedConsecutiveConstant (2 ^ 2) (unitSquareSet (2 ^ 2)) ≤ 4 :=
      Nat.sInf_le hmem
    exact le_trans hle1 (le_trans hle2 hle3)
  have h3 : 3 ∉ weightedConsecutiveDefiningSet n (squareSet n) := by
    intro hmem3
    obtain ⟨_, hforce⟩ := mem_weightedConsecutiveDefiningSet.mp hmem3
    obtain ⟨J, hJ, _, a, ha, hsum⟩ := hforce S
    exact hav (hasWeightedZeroSumSubseq_iff.mpr ⟨J, hJ, a, ha, hsum⟩)
  have h2 : 2 ∉ weightedConsecutiveDefiningSet n (squareSet n) := by
    intro hmem2
    obtain ⟨_, hforce⟩ := mem_weightedConsecutiveDefiningSet.mp hmem2
    let e2 : Fin 2 ↪ Fin 3 :=
      ⟨fun i => ⟨i.val, by have hi := i.2; omega⟩,
        fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    exact hav (hasWeightedZeroSumSubseq_of_consec_reindex (hforce (fun i => S (e2 i))))
  have h1 : 1 ∉ weightedConsecutiveDefiningSet n (squareSet n) := by
    intro hmem1
    obtain ⟨_, hforce⟩ := mem_weightedConsecutiveDefiningSet.mp hmem1
    let e1 : Fin 1 ↪ Fin 3 :=
      ⟨fun _ => 0, fun i j _ => Fin.ext (by have hi := i.2; have hj := j.2; omega)⟩
    exact hav (hasWeightedZeroSumSubseq_of_consec_reindex (hforce (fun i => S (e1 i))))
  have hC : weightedConsecutiveConstant n (squareSet n) = 4 := by
    apply le_antisymm hC4
    change 4 ≤ sInf (weightedConsecutiveDefiningSet n (squareSet n))
    by_contra hlt
    have hmem := Nat.sInf_mem hne
    have hcases : sInf (weightedConsecutiveDefiningSet n (squareSet n)) = 0 ∨
        sInf (weightedConsecutiveDefiningSet n (squareSet n)) = 1 ∨
        sInf (weightedConsecutiveDefiningSet n (squareSet n)) = 2 ∨
        sInf (weightedConsecutiveDefiningSet n (squareSet n)) = 3 := by omega
    rcases hcases with h0 | ha | hb | hc
    · rw [h0] at hmem
      exact absurd (mem_weightedConsecutiveDefiningSet.mp hmem).1 (lt_irrefl 0)
    · rw [ha] at hmem
      exact absurd hmem h1
    · rw [hb] at hmem
      exact absurd hmem h2
    · rw [hc] at hmem
      exact absurd hmem h3
  have hD : weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) = 4 := by
    apply le_antisymm
    · have hCmem : weightedConsecutiveConstant n (squareSet n) ∈
          weightedConsecutiveDefiningSet n (squareSet n) := Nat.sInf_mem hne
      have hle := weightedDavenport_le_of_mem_definingSet hCmem
      rw [hC] at hle
      simpa using hle
    · exact weightedDavenport_squareSet_evenSquare_lowerBound n hn heven hsquare
  exact ⟨hne, hD, hC⟩

end MetaMathlibExt
