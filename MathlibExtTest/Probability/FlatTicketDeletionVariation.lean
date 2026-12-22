/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FlatTicketDeletionVariation
import Mathlib.Tactic

/-! # Leave-one-ticket variation of a flat source

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, flat-source discussion, pp. 173–174. Vadhan defines statistical distance and flat sources. The finite leave-one-out correction here concerns a supplied labeled support and a given comparison law, not the construction of an extractor. -/

open MathlibExt.Probability.FlatTicketDeletionVariation
namespace FlatTicketDeletionVariationTest
-- With one ticket of each label the original fair comparison has zero discrepancy.
-- Removing either ticket leaves the two cells half a unit above and below the reference.
example : dev 2 1 (1/2)=0 ∧ dev 1 1 (1/2)=1/2 ∧ dev 1 0 (1/2)= -(1/2) := by norm_num [dev]
end FlatTicketDeletionVariationTest
