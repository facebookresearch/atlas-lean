/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.DraftOwnerPrecedence
import Mathlib.Tactic

open MathlibExt.GameTheory.DraftOwnerPrecedence

example : (orders (fun i j : Bool => i=false ∧ j=true) Finset.univ 2).card=1 := by decide
