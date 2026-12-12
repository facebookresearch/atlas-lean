/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import MathlibExt.Combinatorics.InfiniteWord.ThueMorse
public import MathlibExt.Combinatorics.InfiniteWord.ThueMorseFactors
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.Combinatorics.Words.BalancedDyadicNestedEventuallyPeriodic
public import MathlibExt.Combinatorics.Words.BalancedNestedXor
public import MathlibExt.Combinatorics.Words.CobhamUniformMorphism
public import MathlibExt.Combinatorics.Words.MetaAutomaticOne
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwo
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwoAffine
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDigitMask
public import MathlibExt.Combinatorics.Words.RegularSequence
public import MathlibExt.Combinatorics.Words.RightSpecialFactors
public import MathlibExt.Combinatorics.Words.ThueMorseQuarto
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDigitFormula
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDFAO
public import MathlibExt.Combinatorics.Words.ThueMorseQuartoFactors
public import MathlibExt.Combinatorics.Words.MetaAutomaticOneDFAO
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesIsKAutomaticSequenceOfDigitRecurrence
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityFormula
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityFormula
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticComplexityIsTheta
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesThueMorseQuartoComplexityTwoPow
public import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityTwoPow

namespace MetaMathlibExt

open Filter Asymptotics

@[expose] public section

/-- **First sixteen terms of $\mathcal{M}_1$.** Writing the values of the meta-automatic sequence
$\mathcal{M}_1$ as $0$ and $1$, the terms $\mathcal{M}_1(0), \dots, \mathcal{M}_1(15)$ are
$0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Section 3. -/
public theorem metaAutomaticOne_small : (List.range 16).map metaAutomaticOne =
    [false, true, true, false, true, false, true, false, true, false, true, false, false,
      true, false, true] := by
  simp [List.range_succ, metaAutomaticOne]


/-- **$\mathcal{M}_1$ as a coding of a uniform morphism fixed point.** Let $\sigma$ be the
$4$-uniform morphism on $\{0, 1, 2, 3\}$ with $\sigma(0) = 0112$, $\sigma(1) = 1230$,
$\sigma(2) = 2301$ and $\sigma(3) = 3023$, and write $\sigma(c)_r$ for the letter of $\sigma(c)$
at position $r$, counted from $0$. There is a sequence $w : \mathbb{N} \to \mathbb{N}$ with
$w(0) = 0$ and $w(4n + r) = \sigma(w(n))_r$ for all $n \in \mathbb{N}$ and $r < 4$, such that,
reading the values of the meta-automatic sequence $\mathcal{M}_1$ as $0$ and $1$,
$\mathcal{M}_1(n) = w(n) \bmod 2$ for every $n \in \mathbb{N}$. In other words, $\mathcal{M}_1$
is the image of the fixed point of $\sigma$ starting with $0$ under the coding $0, 2 \mapsto 0$,
$1, 3 \mapsto 1$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Corollary 16 (`jis-2026-26.4.1-cor-16`). -/
public theorem_wanted metaAutomaticOne_morphism_coding :
    ∃ w : ℕ → ℕ, w 0 = 0 ∧
      (∀ n r, r < 4 → w (4 * n + r) =
        ([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD (w n) []).getD r 0) ∧
      ∀ n, metaAutomaticOne n = decide (w n % 2 = 1)

/-- **Right-special factor counts of automatic sequences are regular.** Let $k$ be a natural
number and $a$ an infinite binary word that is $k$-automatic, and for each $n$ let
$\mathrm{RS}_a(n)$ be the set of right-special factors of $a$ of length $n$. Then the integer
sequence $n \mapsto \#\mathrm{RS}_a(n)$ is $k$-regular. Moreover, for every natural number $C$
with $\#\mathrm{RS}_a(n) \le C$ for all $n$, the sequence $n \mapsto \#\mathrm{RS}_a(n)$, taken
with values in $\{0, 1, \ldots, C\}$, is $k$-automatic.

The source also states that this sequence is effectively computable from any automaton for
$a$; that algorithmic claim is not part of this statement.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Lemma 28 (`jis-2026-26.4.1-lem-28`). -/
public theorem_wanted rightSpecial_count_regular (k : ℕ) (a : ℕ → Bool)
    (ha : IsKAutomaticSequence k a) :
    IsKRegularSequence k (fun n => ((rightSpecialFactors a n).ncard : ℤ)) ∧
      ∀ C : ℕ, (∀ n, (rightSpecialFactors a n).ncard ≤ C) →
        IsKAutomaticSequence k (fun n => Fin.ofNat (C + 1) (rightSpecialFactors a n).ncard)


end

end MetaMathlibExt
