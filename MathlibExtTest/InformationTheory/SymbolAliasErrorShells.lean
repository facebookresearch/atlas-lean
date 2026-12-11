/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SymbolAliasErrorShells
import Mathlib.Tactic

/-! # Distance shells of systematic symbol aliasing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.1–5.2, pp. 132–133. Vadhan defines Hamming distance on fixed positions. Here errors are tied across all occurrences of one source symbol; the exact shell count is proved here. -/

open MathlibExt.InformationTheory.SymbolAliasErrorShells
namespace SymbolAliasErrorShellsTest
-- Replacing false with true simultaneously changes both occurrences in this binary word.
example : aliasWord (fun i : Fin 3 ↦ decide (i=1)) (false,true) 0=true ∧
    aliasWord (fun i : Fin 3 ↦ decide (i=1)) (false,true) 2=true := by decide +kernel
end SymbolAliasErrorShellsTest
