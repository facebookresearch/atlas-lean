/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AffineKeyMarginalBackprojection
import Mathlib.Tactic

/-! # Affine seed weights from unpaired key histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan constructs affine hash maps over a finite field. The inverse for unknown seed weights from separate key observations is proved here. -/

open MathlibExt.Combinatorics.AffineKeyMarginalBackprojection
namespace AffineKeyMarginalBackprojectionTest
example : obs (fun _ _ : ZMod 2 ↦ (1/4:ℝ)) 1 0=1/2 := by norm_num [obs,ZMod.card]
end AffineKeyMarginalBackprojectionTest
