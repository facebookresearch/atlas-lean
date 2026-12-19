/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StridedTripleTicketParity
import Mathlib.Tactic

/-! # Strided parity scans for three marked tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan discusses finite uniform sources. The strided three-mark parity model and its clock ambiguity are derived here. -/

namespace StridedTripleTicketParityTest
open MathlibExt.InformationTheory.StridedTripleTicketParity

example : reading 8 2 1 8 0 1 = reading 30 11 2 1 0 1 := by norm_num [reading]

end StridedTripleTicketParityTest
