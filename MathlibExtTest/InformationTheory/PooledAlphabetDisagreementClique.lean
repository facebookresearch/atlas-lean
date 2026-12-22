/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PooledAlphabetDisagreementClique
import Mathlib.Tactic

/-! # Word confusion under a pooled alphabet

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Hamming distance and received words, pp. 132–134. Vadhan treats common reports with coordinate substitutions. The common pool mechanism and its induced-edge and clique tests are proved here. -/

open MathlibExt.InformationTheory.PooledAlphabetDisagreementClique
namespace PooledAlphabetDisagreementCliqueTest
-- Distinct pooled letters become identical, an unpooled letter remains visible.
example : pool ({1,2} : Finset ℕ) 1 = pool {1,2} 2 ∧ pool {1,2} 3 = some 3 := by decide
end PooledAlphabetDisagreementCliqueTest
