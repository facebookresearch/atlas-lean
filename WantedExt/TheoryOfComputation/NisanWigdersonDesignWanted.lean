/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.NisanWigdersonDesign
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

namespace Cslib.NisanWigdersonDesignWanted

open Cslib.NisanWigdersonDesign

/-- **Combinatorial designs for the Nisan–Wigderson generator.** For positive
integers `ℓ`, `n`, and `a` with `a < n` and `ℓ > 10 n² / a`, greedy search
constructs an `(ℓ, n, a)`-design of size exactly `⌊2^(a/10)⌋` in time `2^{O(ℓ)}`.
Division and exponentiation in this size formula are over the reals; the
executable search uses the integer tenth root of `2 ^ a`.

The family is indexed by its list positions, and `Fin ℓ` represents `{1, …, ℓ}`
by sending `i` to `i.val + 1`. The greedy search is the fixed mask enumeration
`Cslib.NisanWigdersonDesign.greedyDesign`, the design predicate is
`Cslib.NisanWigdersonDesign.IsDesign`, and the output is the encoding
`Cslib.NisanWigdersonDesign.encodeDesign`. One machine, with finite alphabets on all its stacks,
computes its bracketed characteristic-vector output on binary-encoded inputs.
Its actual execution steps are bounded by `C * 2 ^ (c * ℓ)`, with positive
constants `C` and `c` shared by all inputs. Mathlib's finite multi-stack
Turing machines provide the standard deterministic computation model.

Sources: N. Nisan and A. Wigderson, "Hardness vs randomness", Journal of
Computer and System Sciences 49(2):149–167, 1994; S. Arora and B. Barak,
Computational Complexity: A Modern Approach, web draft of September 28, 2006,
Section 17.2.2, Definition 17.17 and Lemmas 17.18–17.19; Cambridge University
Press, 2009. -/
theorem_wanted nisan_wigderson_design :
  ∃ M : Turing.TM2ComputableAux
      (Bool ⊕ (Bool ⊕ Bool)) Computability.Γ',
    (∀ k : M.tm.K, Finite (M.tm.Γ k)) ∧
    ∃ C c : ℕ, 0 < C ∧ 0 < c ∧
      ∀ (ℓ n a : ℕ) (_hℓ : 0 < ℓ) (_hn : 0 < n) (_ha : 0 < a)
        (_han : a < n) (_hbound : 10 * (n : ℝ) ^ 2 / (a : ℝ) < (ℓ : ℝ)),
        let S := greedyDesign ℓ n a
        IsDesign ℓ n a S ∧
        S.length = ⌊(2 : ℝ) ^ ((a : ℝ) / 10)⌋₊ ∧
        Nonempty (Turing.TM2OutputsInTime M.tm
          (((Computability.encodingProd Computability.encodingNatBool
            (Computability.encodingProd Computability.encodingNatBool
              Computability.encodingNatBool)).encode (ℓ, n, a)).map
                M.inputAlphabet.symm)
          (some ((encodeDesign ℓ S).map M.outputAlphabet.symm))
          (C * 2 ^ (c * ℓ)))

end Cslib.NisanWigdersonDesignWanted
