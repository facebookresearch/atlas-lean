/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape

/-!
# Hard-core predicates

A polynomial-time computable predicate `b` on binary words is *hard-core* for a polynomial-time
computable function `f` on binary words when no uniform probabilistic polynomial-time machine,
given `1ⁿ` and `f(x)` for a uniformly random `n`-bit word `x`, outputs `b(x)` with probability
more than negligibly above `1/2`.

## Main definitions

* `hardCorePredictSucc`: the probability that a machine run on `(1ⁿ, f(x))` outputs `b(x)`.
* `IsHardCorePredicate`: `f` and `b` are polynomial-time computable, and for every uniform
  probabilistic polynomial-time machine this probability is at most `1/2` plus a negligible
  function of `n`.

## Main results

* `hardCorePredictSucc_nonneg`, `hardCorePredictSucc_le_one`: the success probability lies in
  `[0, 1]`.

## Implementation notes

* Words are lists of booleans, and `1ⁿ` is the list of `n` copies of `true`. The machine reads
  the pair `(1ⁿ, f(x))` as one binary word, the canonical self-delimiting bitstring encoding of the
  pair (`bitEncode`).
* The machine predicts by writing the one-letter word `[b(x)]` on its output tape; every other
  output word, the empty word included, counts as a wrong prediction.
* Polynomial-time computability of `f` and `b` is `IsPolyTime` for the canonical bitstring
  encodings. The predictors are the uniform probabilistic polynomial-time random-tape machines
  of `Cslib.Turing.RandomTapeTM.IsPPT`, and a machine's prediction has the distribution
  `Cslib.Turing.RandomTapeTM.outputLaw`.
* Only the excess of the success probability over `1/2` is bounded: the condition asks for a
  negligible function `e` with `p_n - 1/2 ≤ e(n)` for every `n`, not for a bound on
  `|p_n - 1/2|`.

## References

* O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge University Press,
  2001, Section 2.5.
* R. Pass and A. shelat, *A Course in Cryptography*, Cornell University, 2010, §3.3.3,
  Definition 78.3, p. 78.
-/

@[expose] public section

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Cslib.Turing

namespace Cslib.Complexity.Classes

/-- **Prediction success probability for a hard-core predicate.** Let $f$ map binary words to
binary words, let $b$ be a predicate on binary words, and let $M$ be a uniform probabilistic
polynomial-time random-tape machine. For $n \in \mathbb{N}$, the success probability of $M$ at
length $n$ is

$$p_n = \frac{1}{2^n} \sum_{x \in \{0,1\}^n} \Pr\bigl[M(\langle 1^n, f(x) \rangle) = b(x)\bigr],$$

the probability, over a uniformly random $n$-bit word $x$ and the random tape of $M$, that $M$,
run on the canonical self-delimiting binary encoding $\langle 1^n, f(x) \rangle$ of the pair of
the word $1^n$ of $n$ ones and the word $f(x)$, outputs the one-letter word $b(x)$. Any other
output word, the empty word included, is a wrong prediction.

Source: R. Pass and A. shelat, *A Course in Cryptography*, Cornell University, 2010, §3.3.3,
Definition 78.3, p. 78 (the probability that the adversary $A$, given $1^n$ and $f(x)$ for a
uniformly random input $x$, outputs $h(x)$); the encoding of the pair as one binary word is
introduced here. -/
noncomputable def hardCorePredictSucc (f : List Bool → List Bool) (b : List Bool → Bool)
    {k s : ℕ} (M : RandomTapeTM k s) (hM : M.IsPPT) (n : ℕ) : ℝ :=
  (∑ x : Fin n → Bool,
      (M.outputLaw hM (bitEncode (List.replicate n true, f (List.ofFn x)))
        [b (List.ofFn x)]).toReal) / 2 ^ n

/-- **Hard-core predicates.** Let $f$ map binary words to binary words and let $b$ be a
predicate on binary words. Then $b$ is a hard-core predicate of $f$ when $f$ and $b$ are
polynomial-time computable and, for every uniform probabilistic polynomial-time random-tape
machine $M$, there is a negligible function $e : \mathbb{N} \to \mathbb{Q}$ (for every
$c \in \mathbb{N}$, $e(n) \le 1/n^c$ for all large enough $n$) with $p_n - 1/2 \le e(n)$ for
every $n \in \mathbb{N}$. Here

$$p_n = \frac{1}{2^n} \sum_{x \in \{0,1\}^n} \Pr\bigl[M(\langle 1^n, f(x) \rangle) = b(x)\bigr]$$

is the probability, over a uniformly random $n$-bit word $x$ and the random tape of $M$, that
$M$, run on the canonical self-delimiting binary encoding $\langle 1^n, f(x) \rangle$ of the pair
of the word $1^n$ of $n$ ones and the word $f(x)$, outputs the one-letter word $b(x)$; any other
output word is a wrong prediction. Polynomial-time computability is with respect to the
canonical bitstring encodings of words and booleans. Only the excess of $p_n$ over $1/2$ is
bounded.

Source: O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge University
Press, 2001, Section 2.5 (hard-core predicates); R. Pass and A. shelat, *A Course in
Cryptography*, Cornell University, 2010, §3.3.3, Definition 78.3, p. 78, which gives the
adversary the input $(1^n, f(x))$ and quantifies over non-uniform adversaries, where this
definition quantifies over uniform machines. Neither definition restricts $f$; the requirement
that $f$ be polynomial-time computable is introduced here, so no predicate is hard-core for an
$f$ that is not polynomial-time computable. -/
def IsHardCorePredicate (f : List Bool → List Bool) (b : List Bool → Bool) : Prop :=
  IsPolyTime f ∧ IsPolyTime b ∧
    ∀ (k s : ℕ) (M : RandomTapeTM k s) (hM : M.IsPPT),
      ∃ e : ℕ → ℚ, Negligible e ∧ ∀ n, hardCorePredictSucc f b M hM n - 1 / 2 ≤ e n

variable (f : List Bool → List Bool) (b : List Bool → Bool) {k s : ℕ} (M : RandomTapeTM k s)
  (hM : M.IsPPT) (n : ℕ)

/-- **The prediction success probability is nonnegative.** For every map $f$ of binary words,
predicate $b$, uniform probabilistic polynomial-time random-tape machine $M$ and length $n$, the
success probability $p_n$ of $M$ at predicting $b(x)$ from $(1^n, f(x))$ is at least $0$.

Source: derived here. -/
theorem hardCorePredictSucc_nonneg : 0 ≤ hardCorePredictSucc f b M hM n := by
  unfold hardCorePredictSucc
  positivity

/-- **The prediction success probability is at most one.** For every map $f$ of binary words,
predicate $b$, uniform probabilistic polynomial-time random-tape machine $M$ and length $n$, the
success probability $p_n$ of $M$ at predicting $b(x)$ from $(1^n, f(x))$ is at most $1$.

Source: derived here. -/
theorem hardCorePredictSucc_le_one : hardCorePredictSucc f b M hM n ≤ 1 := by
  unfold hardCorePredictSucc
  rw [div_le_one (by positivity)]
  calc ∑ x : Fin n → Bool,
        (M.outputLaw hM (bitEncode (List.replicate n true, f (List.ofFn x)))
          [b (List.ofFn x)]).toReal
      ≤ ∑ _x : Fin n → Bool, (1 : ℝ) := by
        gcongr with x
        exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq
          ENNReal.toReal_one
    _ = 2 ^ n := by simp

end Cslib.Complexity.Classes
