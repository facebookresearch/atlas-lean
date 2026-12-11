/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Fixed-length binary source codes -/

@[expose] public section

namespace InformationTheory

open scoped NNReal ENNReal

/-- **Fixed-length binary block code.** For a nonempty finite alphabet $X$, a positive block
length $n$ and a bit budget $m\ge 0$, a code consists of a deterministic encoder
$e:X^n\to\{0,1\}^m$ and decoder $d:\{0,1\}^m\to X^n$. No injectivity is required. At $m=0$
the only binary word is the empty word.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Definition 11.1 and Remark 11.1, pp. 213–214, defines fixed binary output
length with an erasure decoder, then allows undetected errors. The block alphabet and
erasure-free decoder here are this formalization’s choices.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
structure FixedLengthBinaryBlockCode (X : Type*) [Finite X] [Nonempty X] (n : ℕ+) (m : ℕ) where
  encode : (Fin n → X) → (Fin m → Bool)
  decode : (Fin m → Bool) → (Fin n → X)

namespace FixedLengthBinaryBlockCode

/-- **Block error probability.** For a fixed-length binary code with encoder $e$ and decoder $d$
on blocks of positive length over a nonempty finite alphabet, and a block $X^n$ with law $P$,
the error is $P\{x:d(e(x))\ne x\}$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Remark 11.1, pp. 213–214, uses the probability of mismatch when undetected
errors are allowed and retains an erasure symbol in the decoder alphabet. The erasure-free
block version is defined here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
noncomputable def errorProbability {X : Type*} [Finite X] [Nonempty X] {n : ℕ+} {m : ℕ}
    (C : FixedLengthBinaryBlockCode X n m) (P : PMF (Fin n → X)) : ℝ≥0∞ :=
  P.toOuterMeasure {x | C.decode (C.encode x) ≠ x}

/-- **Rounded fixed-length bit budget.** For block length $n\ge 1$ and target rate $R\ge 0$
bits per symbol, use $\lceil nR\rceil$ bits per block.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Definition 11.1, p. 213, specifies a fixed integer output length. Choosing
the ceiling of block length times rate is a convention of this formalization.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
noncomputable def bitBudget (n : ℕ+) (R : ℝ≥0) : ℕ := ⌈(n : ℕ) * R⌉₊

end FixedLengthBinaryBlockCode

end InformationTheory
