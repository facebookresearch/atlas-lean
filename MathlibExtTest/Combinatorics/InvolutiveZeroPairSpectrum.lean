/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.InvolutiveZeroPairSpectrum
import Mathlib.Tactic

/-! # Paired polynomial zero tests under an involution

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, polynomial evaluation and root bounds, pp. 13–15. Vadhan samples evaluation points to test polynomial identities. The full finite double-zero spectrum for an involutive second query is proved here. -/

namespace InvolutiveZeroPairSpectrumTest
open Polynomial MathlibExt.Combinatorics.InvolutiveZeroPairSpectrum
example : hits (Polynomial.X : ℚ[X]) (fun i : Bool ↦ if i then 0 else 1)={true} := by
  ext i; cases i <;> simp [hits]
end InvolutiveZeroPairSpectrumTest
