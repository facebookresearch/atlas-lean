/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommonTranslationTestQuotient
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! # Testing after a shared group translation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.3, translations of finite sets, pp. 57–58; §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan uses translations on bit strings and defines statistical difference. The finite abelian pair law and exact test comparison are proved here. -/

open MathlibExt.Probability.CommonTranslationTestQuotient
namespace CommonTranslationTestQuotientTest
-- On a two-element group the pair (0,1) receives half the total mass at difference one.
example (p : ZMod 2 → ZMod 2 → ℝ) : masked p 0 1=diff p 1/2 := by
  simpa using (tests p p).1 0 1
end CommonTranslationTestQuotientTest
