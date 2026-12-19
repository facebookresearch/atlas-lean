/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FallingFactorialTicketRegistration
import Mathlib.Tactic

/-! # Independent calibration of falling-factorial ticket reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan represents a flat source by a uniform finite support. The same-label sampling registers and their inverse are derived here. -/

namespace FallingFactorialTicketRegistrationTest
open MathlibExt.InformationTheory.FallingFactorialTicketRegistration

example : scan 5 2 3 4 1 2 3=(11,62,243) := by norm_num [scan]

end FallingFactorialTicketRegistrationTest
