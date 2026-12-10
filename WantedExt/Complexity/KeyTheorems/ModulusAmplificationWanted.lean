/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Parity
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Complexity.ParityModulusAmplificationRuntime

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ModulusAmplification

open Cslib.Complexity.ParityModulusAmplification
open Cslib.Complexity.ParityModulusAmplification.Runtime

/-- **Modulus amplification for parity satisfiability.** There is a single deterministic
polynomial-time transformation of a Boolean formula and a unary parameter `m ≥ 1` into an
unquantified Boolean formula whose satisfying-assignment count is congruent to `-1` modulo
`2^(m+1)` when the input count is odd, and to `0` modulo `2^(m+1)` when it is even.

`Formula` records a finite variable universe and an AND/OR/NOT formula with Boolean constants;
`modelCount` counts all assignments to that universe, including unused variables. The input
encoding `amplificationInputEncoding` writes `m` in unary followed by the formula's counted
preorder encoding. The output encoding is `framedEncoding`, and the output type `Formula`
guarantees a well-formed unquantified formula.

Sources: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009; January 2007 web draft, §9.3.3, Lemma 9.19 and its proof, pp. 9.13–9.14,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
S. Toda, "PP is as hard as the polynomial-time hierarchy", *SIAM Journal on Computing*
20(5):865–877, 1991. -/
public theorem_wanted modulus_amplification :
    ∃ transform : Formula × ℕ → Formula,
      @MetaMathlibExt.ComplexityTheory.IsPolyTime (Formula × ℕ) Formula
        amplificationInputEncoding framedEncoding transform ∧
      ∀ (ψ : Formula) (m : ℕ), 1 ≤ m →
        (Odd (modelCount ψ) →
          Int.ModEq ((2 : ℤ) ^ (m + 1)) (modelCount (transform (ψ, m)) : ℤ) (-1)) ∧
        (Even (modelCount ψ) →
          Int.ModEq ((2 : ℤ) ^ (m + 1)) (modelCount (transform (ψ, m)) : ℤ) 0)

end MetaMathlibExt.Complexity.KeyTheorems.ModulusAmplification
