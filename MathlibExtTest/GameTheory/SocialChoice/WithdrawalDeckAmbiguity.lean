/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.WithdrawalDeckAmbiguity
import Mathlib.Tactic

open MathlibExt.GameTheory.WithdrawalDeckAmbiguity

example : votes (fun S : Finset ℕ => (S.card : ℤ)) {0, 1}=4 := by decide
