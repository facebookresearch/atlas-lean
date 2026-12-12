/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SharedLineIdentityAudits
import Mathlib.Tactic

/-! # Shared-line batch identity testing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Algorithm 2.3 and Lemma 2.4, pp. 13–14. Vadhan tests polynomial identities by random evaluation and states the root bound. The coupled-line batch experiment and separate error counts are proved here. -/

open MathlibExt.Combinatorics.SharedLineIdentityAudits
namespace SharedLineIdentityAuditsTest
-- With outer polynomial Y, restriction to the graph X vanishes at only the grid site zero.
open Polynomial in
example : undetected (X : Polynomial (Polynomial ℚ)) X {0,1} 1=1 := by
  classical
  norm_num [undetected,Finset.powersetCard_one,Finset.filter_insert]
end SharedLineIdentityAuditsTest
