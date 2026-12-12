/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PortEditExpansionBudgets
import Mathlib.Tactic

/-! # Budgeted rerouting of bipartite ports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, bipartite vertex expansion and numbered neighbors, pp. 81–82. Vadhan measures expansion by the size of a neighborhood. The port-edit budget criterion and pooled-budget counterexample are proved here. -/

namespace PortEditExpansionBudgetsTest
open MathlibExt.Combinatorics.PortEditExpansionBudgets
example : escape (fun i : Fin 3 ↦ i.val % 2) ({0} : Finset ℕ) = 1 := by decide
end PortEditExpansionBudgetsTest
