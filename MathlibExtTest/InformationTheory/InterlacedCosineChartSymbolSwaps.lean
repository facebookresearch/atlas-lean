/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.InterlacedCosineChartSymbolSwaps
import Mathlib.Tactic

/-! # Undetectable swaps between nonuniform evaluation keys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), *Foundations and Trends in Theoretical Computer Science* 7(1–3), 2012, §5.1.3, Construction 5.14, p. 139. Vadhan evaluates polynomials on a fixed finite-field chart. This result instead concerns real nodes and changes of transmitted position labels. -/

namespace InterlacedCosineChartSymbolSwapsTest
open MathlibExt.InformationTheory.InterlacedCosineChartSymbolSwaps

example : key (0 : Fin 1) = 0 := by
  simp [key]; convert Real.cos_pi_div_two using 1; congr 1; ring

end InterlacedCosineChartSymbolSwapsTest
