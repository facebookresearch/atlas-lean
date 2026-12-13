/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlackoutFlatnessLevelCertificate
import Mathlib.Tactic

/-! # Retained ticket flatness after one complete label loss

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan models flat sources by uniform subsets of a population. The cap-constrained thinning followed by adversarial whole-label loss is derived here. -/

namespace BlackoutFlatnessLevelCertificateTest
open MathlibExt.InformationTheory.BlackoutFlatnessLevelCertificate

example : safe (fun _ : Fin 3 ↦ 2) 6 (1/2) ∧ ¬safe (fun _ : Fin 3 ↦ 2) 6 (1/3) := by
  refine ⟨⟨by intro; norm_num,fun _ _ _ ↦ by norm_num⟩,?_⟩
  intro h; have z := h.2 0 1 (by decide); norm_num at z

end BlackoutFlatnessLevelCertificateTest
