/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.QuotaTableAgreementFrontier
import Mathlib.Tactic

/-! # Per-bucket retention under new table quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, finite dictionary tables, pp. 66–67. Vadhan describes dictionaries indexed by hash addresses. The quota migration problem and simultaneous retention formula are proved here. -/

open MathlibExt.Combinatorics.QuotaTableAgreementFrontier
namespace QuotaTableAgreementFrontierTest
-- Swapping the two target slots restores the two opposite initial addresses.
example : (kept id Bool.not (Equiv.swap true false) true).card=1 := by decide
end QuotaTableAgreementFrontierTest
