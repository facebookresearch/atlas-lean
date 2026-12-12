/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DerivativeCodeAnchorThreshold
import Mathlib.Tactic

/-! # Anchoring a polynomial derivative in prime characteristic

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; §2.1, Lemma 2.4, p. 14. Vadhan describes polynomial evaluation codes and uses a root bound. The derivative report and exact anchor criterion are proved here. -/

open MathlibExt.InformationTheory.DerivativeCodeAnchorThreshold
namespace DerivativeCodeAnchorThresholdTest
-- In characteristic two, the square monomial and zero have identical formal derivatives.
open Polynomial in
example : ((X : Polynomial (ZMod 2))^2).derivative=0 := by
  have vanish (d : ℕ) [CharP (ZMod 2) d] : derivative ((X : Polynomial (ZMod 2))^d)=0 := by
    rw [derivative_pow]; simp
  exact vanish 2
end DerivativeCodeAnchorThresholdTest
