/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Coding.RandomCheckChannelCoding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Binary syndrome decoding on small check matrices -/

namespace Cslib.CodingTheory.RandomCheckChannelCodingTest

open RandomCheckChannelCoding LinearCode BoundedDistanceBSC ProbabilityTheory Finset Matrix

private abbrev B := ZMod 2
private def H : Matrix (Fin 2) (Fin 3) B := !![1, 0, 1; 0, 1, 1]
private def T : Finset (Fin 3 → B) := Hamming.ball 0 1

-- The three nonzero columns have different syndromes. The received word 011 is one bit
-- from the transmitted codeword 111; the decoder need not know the transmitted word.
example : decode H T ![0, 1, 1] = some ![1, 1, 1] := by decide +kernel

-- Two single flips with identical syndrome lead to rejection, not an arbitrary correction.
example : decode (!![1, 1] : Matrix (Fin 1) (Fin 2) B) (Hamming.ball 0 1) ![0, 1] = none := by
  decide +kernel

-- For each kernel word the decoder fails exactly on two or more flips. At crossover 1/4,
-- the actual product measure of this event is 3·(1/4)^2·(3/4)+(1/4)^3 = 5/32.
example (c : Fin 3 → B) (hc : c ∈ ofParityCheck H) :
    (bscMeasure 3 (1 / 4) (by norm_num) (by norm_num)).real
      {e | decode H T (c + e) ≠ some c} = 5 / 32 := by
  have hcases : ∀ c : Fin 3 → B, syndrome H c = 0 → ∀ e,
      (decode H T (c + e) ≠ some c ↔ 2 ≤ hammingNorm e) := by decide +kernel
  have hset : {e | decode H T (c + e) ≠ some c} = {e | 2 ≤ hammingNorm e} :=
    Set.ext fun e ↦ hcases c (mem_ofParityCheck.mp hc) e
  rw [hset, bsc_real_weight_ge_eq_binomTail]
  norm_num [binomTail, show Icc 2 3 = ({2, 3} : Finset ℕ) by decide, Nat.choose]

end Cslib.CodingTheory.RandomCheckChannelCodingTest
