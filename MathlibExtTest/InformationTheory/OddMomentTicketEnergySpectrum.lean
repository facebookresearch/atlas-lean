/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OddMomentTicketEnergySpectrum
import Mathlib.Tactic

/-! # Odd moments and retained ticket energy

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan considers uniform finite sources. The bounded four-score ticket window with two odd-moment constraints and its energy lattice are derived here. -/

namespace OddMomentTicketEnergySpectrumTest
open MathlibExt.InformationTheory.OddMomentTicketEnergySpectrum

example : table 4 4 4 4 6 0 0 12 2 2 1 1 := by unfold table; decide

end OddMomentTicketEnergySpectrumTest
