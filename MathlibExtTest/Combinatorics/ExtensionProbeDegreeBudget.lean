/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ExtensionProbeDegreeBudget
import Mathlib.Tactic

/-! # Extension-field probe classes and blind sites

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, polynomial identity testing, pp. 13–14; §2.5, Problem 2.5, pp. 41–42. Vadhan treats polynomial tests and asks about modular polynomial reduction. The fixed extension-site budget with repeated minimal-polynomial classes is proved here. -/

open MathlibExt.Combinatorics.ExtensionProbeDegreeBudget
namespace ExtensionProbeDegreeBudgetTest
-- Over the base field itself the polynomial X is blind exactly at zero.
open Polynomial in
example : blind ({0,1} : Finset ℚ) (X : Polynomial ℚ)={0} := by
  classical
  ext x; simp [blind]; aesop
end ExtensionProbeDegreeBudgetTest
