/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumSquareSetConstantsEvenSquare
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumSquareSetConstantsNonsquareEvenTwoValuation

/-!
# Lower bound for the square-weighted Davenport constant at even 2-adic valuation

The bound follows from the exact values: four for an even square, and three for a
nonsquare whose 2-adic valuation is even.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*,
Journal of Integer Sequences 27 (2024), Article 24.6.6, Theorem 20, p. 9,
<https://cs.uwaterloo.ca/journals/JIS/VOL27/Paul2/paul2.pdf#page=9>.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Units modulo n.** For a natural number $n$, $U(n)$ is the set of units of the ring
$\mathbb{Z}/n\mathbb{Z}$ of integers modulo $n$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Introduction. -/
public def unitSet (n : ℕ) : Set (ZMod n) := {x | IsUnit x}

/-- **Weighted zero-sum subsequences are monotone in the weight set.** Let
$A \subseteq B \subseteq \mathbb{Z}/n\mathbb{Z}$ and let $S$ be a finite sequence in
$\mathbb{Z}/n\mathbb{Z}$. If $S$ has an $A$-weighted zero-sum subsequence, then $S$ has a
$B$-weighted zero-sum subsequence.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Introduction. -/
public theorem HasWeightedZeroSumSubseq.mono {n k : ℕ} {A B : Set (ZMod n)}
    {S : Fin k → ZMod n} (hAB : A ⊆ B) (h : HasWeightedZeroSumSubseq A S) :
    HasWeightedZeroSumSubseq B S := by
  rcases h with ⟨J, hJ, a, ha, hsum⟩
  exact ⟨J, hJ, a, fun i hi => hAB (ha i hi), hsum⟩

/-- **The one-term zero sequence has a square-weighted zero sum.** Let $n \ge 2$ and let $S(n)$ be
the set of nonzero squares in $\mathbb{Z}_n$. The sequence over $\mathbb{Z}_n$ whose only term is
$0$ has an $S(n)$-weighted zero sum: there is a weight $a \in S(n)$ with $a \cdot 0 = 0$.

The weight $a = 1$ works; it lies in $S(n)$ because $1 \ne 0$ in $\mathbb{Z}_n$ when $n \ge 2$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Introduction. -/
public theorem zeroSingleton_hasWeightedZeroSum (n : ℕ) (hn : 2 ≤ n) :
    HasWeightedZeroSum (squareSet n) (fun _ : Fin 1 => 0) := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro i
    refine ⟨?_, 1, by simp⟩
    intro h
    have h' : ((1 : ℕ) : ZMod n) = 0 := by simpa only [Nat.cast_one] using h
    have hd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp h'
    exact absurd (Nat.le_of_dvd Nat.one_pos hd)
      (Nat.not_le.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hn))
  · simp

/-- **Square-weighted Davenport constant for an even 2-adic valuation of at least two.** Let
$n \ge 2$ be a natural number whose exponent $v_2(n)$ of $2$ is even and at least $2$. Write
$S(n)$ for the set of nonzero squares in $\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$ and
$D_{S(n)} \in \mathbb{N} \cup \{\infty\}$ for the weighted Davenport constant of $\mathbb{Z}_n$
with weight set $S(n)$, a weight acting by multiplication. Then $D_{S(n)} \ge 3$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 20. -/
public theorem weightedDavenport_squareSet_even_twoValuation_lowerBound (n : ℕ)
    (hn : 2 ≤ n) (hvalEven : Even (n.factorization 2))
    (hval : 2 ≤ n.factorization 2) :
    3 ≤ weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) := by
  by_cases hs : IsSquare n
  · have he : Even n := even_iff_two_dvd.mpr
      (Nat.dvd_of_factorization_pos (by omega : n.factorization 2 ≠ 0))
    rw [(squareSet_constants_evenSquare n hn he hs).2.1]
    decide
  · exact (squareSet_constants_nonsquare_even_twoValuation n hn hs hvalEven).2.1.ge

end

end MetaMathlibExt
