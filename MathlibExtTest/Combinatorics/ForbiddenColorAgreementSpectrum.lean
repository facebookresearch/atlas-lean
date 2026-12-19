/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ForbiddenColorAgreementSpectrum
import Mathlib.Tactic

/-! # Agreement spectra with a forbidden ordered color pair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64. Vadhan defines pairwise independence of hash values. The fixed inventories, forbidden ordered pair and integer disagreement spectrum are local. -/

namespace ForbiddenColorAgreementSpectrumTest
open MathlibExt.Combinatorics.ForbiddenColorAgreementSpectrum

example : admits 1 1 1 0 ∧ ¬ admits 1 1 1 1 ∧ admits 1 1 1 2 ∧ admits 1 1 1 3 := by
  simp only [MathlibExt.Combinatorics.ForbiddenColorAgreementSpectrum.spectrum 1 1 1 _
    (by decide) (by decide) (by decide)]; decide

end ForbiddenColorAgreementSpectrumTest
