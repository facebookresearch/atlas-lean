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
output encoding.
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

end Cslib.Crypto.HQCTests
