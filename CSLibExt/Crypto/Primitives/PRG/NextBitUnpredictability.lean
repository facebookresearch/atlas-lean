/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape
public import CSLibExt.Crypto.Framework.Asymptotic
public import MathlibExt.Computability.Complexity

/-!
# Next-bit unpredictability of a generator

A deterministic generator `G` sends an `n`-bit seed to an output word, of length `ℓ n`. A
next-bit predictor is a probabilistic polynomial-time machine that receives the security
parameter in unary, a position `i` and the first `i` bits of the generator's output on a uniform
seed, and whose first output bit guesses the next bit of that output. Its prediction advantage
at `(n, i)` is the probability of a correct guess minus one half (`nextBitAdv`), the probability
being over the seed and the machine's random tape, and the generator is next-bit unpredictable
when the largest advantage over the positions of the output is negligible for every such
predictor (`IsNextBitUnpredictable`).

The predictor is a `Cslib.Turing.RandomTapeTM` that `Cslib.Turing.RandomTapeTM.IsPPT` makes
polynomial-time, and "negligible" is `Cslib.Crypto.Framework.NegligibleAdv`, a bound by a
negligible rational function.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, draft textbook,
  version 0.6, 2023, Section 3.5 ("The next bit test"), Attack Game 3.2 and Definition 3.3,
  p. 64.
* A. C. Yao, "Theory and Application of Trapdoor Functions", Proceedings of the 23rd Annual
  IEEE Symposium on Foundations of Computer Science (FOCS), 1982.
* M. Blum and S. Micali, "How to Generate Cryptographically Strong Sequences of Pseudo-Random
  Bits", SIAM Journal on Computing 13(4), 1984.
-/

@[expose] public section

open Cslib.Turing Cslib.Crypto.Framework MetaMathlibExt.BitstringEncoding

namespace Cslib.Crypto.PRG

variable {k s : ℕ}

/-- **The word a next-bit predictor reads.** At the security parameter `n` and the position `i`,
with `y` the prefix of the generator's output already seen, the predictor reads the bitstring
encoding of `(1ⁿ, i, y)`, the security parameter in unary, as the source's predictor receives
it.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, draft textbook,
version 0.6, 2023, Section 3.5, Attack Game 3.2 and Definition 3.3, p. 64; A. C. Yao, "Theory
and Application of Trapdoor Functions", FOCS 1982. -/
def predictorInput (n i : ℕ) (y : List Bool) : List Bool :=
  bitEncode (List.replicate n true, i, y)

/-- **Next-bit prediction success.** The probability that the predictor `P` guesses the bit at
position `i` of the output of `G` on a uniform `n`-bit seed, having read the security parameter,
the position and the first `i` bits of that output: the average over the `2 ^ n` seeds of the
probability, over the random tape of `P`, that the first bit of its output word is the bit of
`G` at position `i`. A predictor whose output word is empty reads as a guess of `false`, and a
position beyond the output of `G` reads as `false` there.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, draft textbook,
version 0.6, 2023, Section 3.5, Attack Game 3.2 and Definition 3.3, p. 64; A. C. Yao, "Theory
and Application of Trapdoor Functions", FOCS 1982; M. Blum and S. Micali, "How to Generate
Cryptographically Strong Sequences of Pseudo-Random Bits", SIAM Journal on Computing 13(4),
1984. -/
noncomputable def nextBitSucc (G : (n : ℕ) → (Fin n → Bool) → List Bool)
    {P : RandomTapeTM k s} (hP : P.IsPPT) (n i : ℕ) : ℝ :=
  (∑ seed : Fin n → Bool,
    ((P.outputLaw hP (predictorInput n i ((G n seed).take i))).toOuterMeasure
      {w : List Bool | w.headD false = (G n seed).getD i false}).toReal) / 2 ^ n

/-- **Next-bit prediction advantage.** The prediction success of `P` against `G` at `(n, i)`
minus one half, the success of guessing at random.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, draft textbook,
version 0.6, 2023, Section 3.5, Attack Game 3.2 and Definition 3.3, p. 64; A. C. Yao, "Theory
and Application of Trapdoor Functions", FOCS 1982; M. Blum and S. Micali, "How to Generate
Cryptographically Strong Sequences of Pseudo-Random Bits", SIAM Journal on Computing 13(4),
1984. -/
noncomputable def nextBitAdv (G : (n : ℕ) → (Fin n → Bool) → List Bool)
    {P : RandomTapeTM k s} (hP : P.IsPPT) (n i : ℕ) : ℝ :=
  nextBitSucc G hP n i - 1 / 2

/-- **The largest next-bit advantage at one security parameter.** The greatest absolute
prediction advantage of `P` against `G` over the positions `i < ℓ n` of the output, and `0` when
the output is empty.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, draft textbook,
version 0.6, 2023, Section 3.5, Attack Game 3.2 and Definition 3.3, p. 64; A. C. Yao, "Theory
and Application of Trapdoor Functions", FOCS 1982; M. Blum and S. Micali, "How to Generate
Cryptographically Strong Sequences of Pseudo-Random Bits", SIAM Journal on Computing 13(4),
1984. -/
noncomputable def nextBitMaxAdv (G : (n : ℕ) → (Fin n → Bool) → List Bool)
    {P : RandomTapeTM k s} (hP : P.IsPPT) (ℓ : ℕ → ℕ) (n : ℕ) : ℝ :=
  (Finset.range (ℓ n)).fold max 0 fun i => |nextBitAdv G hP n i|

/-- **Next-bit unpredictability of a generator.** A generator `G`, sending each `n`-bit seed to
an output word of length `ℓ n`, is next-bit unpredictable when for every probabilistic
polynomial-time predictor the largest absolute prediction advantage over the positions of the
output is negligible in the security parameter.

The definition does not require the outputs of `G` at `n` to have length `ℓ n`: it scores the
positions `i < ℓ n`, and a position beyond an output reads as `false`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, draft textbook,
version 0.6, 2023, Section 3.5, Attack Game 3.2 and Definition 3.3, p. 64; A. C. Yao, "Theory
and Application of Trapdoor Functions", FOCS 1982; M. Blum and S. Micali, "How to Generate
Cryptographically Strong Sequences of Pseudo-Random Bits", SIAM Journal on Computing 13(4),
1984. -/
def IsNextBitUnpredictable (G : (n : ℕ) → (Fin n → Bool) → List Bool) (ℓ : ℕ → ℕ) : Prop :=
  ∀ {k s : ℕ} (P : RandomTapeTM k s) (hP : P.IsPPT), NegligibleAdv (nextBitMaxAdv G hP ℓ)

end Cslib.Crypto.PRG
