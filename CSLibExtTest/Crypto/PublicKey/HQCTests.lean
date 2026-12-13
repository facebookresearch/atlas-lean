/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.HQC

/-!
# Tests for the HQC-PKE word operations

Small evaluations of truncation, zero padding, parity, block concatenation and the decoder's
output encoding; ciphertext assembly by `encryptionCoins` with zero coins, which yields
`(0, encoded)` for every cyclic model and public key; and the NAND-circuit evaluator on a
one-gate circuit that negates its input.
-/

namespace Cslib.Crypto.HQCTests

open Cslib.Crypto.HQC

example : truncate (by norm_num : 2 ≤ 3) (![1, 0, 1] : Word 3) = ![1, 0] := by decide

example : (pad (![1, 1] : Word 2) : Word 3) = ![1, 1, 0] := by decide

example : parity (![1, 1, 0] : Word 3) = 0 := by decide

example : parity (![1, 1, 1] : Word 3) = 1 := by decide

example : blocks ![(![1, 0] : Word 2), ![0, 1]] = (![1, 0, 0, 1] : Word (2 * 2)) := by decide

example : optionBits (k := 2) none = ![false, false, false] := by decide

example : optionBits (some (![1, 0] : Word 2)) = ![true, false, true] := by decide

/-- With zero randomizers and zero error, the ciphertext is `(0, encoded)`: the first component
is `r₁ + h r₂` and the second the truncation of the padded codeword plus `s r₂ + e`. -/
example {n l : ℕ} (R : CyclicModel n) (hln : l ≤ n) (encoded : Word l) (pk : Word n × Word n) :
    encryptionCoins R hln encoded pk 0 0 0 = (0, encoded) := by
  refine Prod.ext ?_ ?_
  · funext i
    simp [encryptionCoins, CyclicModel.mul]
  · funext i
    simp [encryptionCoins, CyclicModel.mul, truncate, pad]

/-- One NAND gate fed twice by the single input: it computes negation. -/
def nandNot : NANDCircuit 1 1 where
  gates := [(0, 0)]
  acyclic := by decide
  output := fun _ => ⟨1, by decide⟩

example : nandNot.eval ![false] 0 = true := by decide

example : nandNot.eval ![true] 0 = false := by decide

end Cslib.Crypto.HQCTests
