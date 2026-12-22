/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RaggedBlockTicketWindows
import Mathlib.Tactic

/-! # Integer ticket windows for binary conditional splits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.1, Definition 6.26, p. 189. Vadhan bounds conditional atom masses block by block. The ragged integer-quota tree and its exact attainable total windows are derived here. -/

namespace RaggedBlockTicketWindowsTest
open MathlibExt.InformationTheory.RaggedBlockTicketWindows

example : window (.fork (.leaf 0 3) (.fork (.leaf 0 1) (.leaf 0 8)))=(3,6) := by decide

end RaggedBlockTicketWindowsTest
