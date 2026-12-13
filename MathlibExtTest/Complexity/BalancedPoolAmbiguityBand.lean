/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedPoolAmbiguityBand
import Mathlib.Tactic

open Finset

-- Independent ticket draws from two four-name pools of size six. The
-- labelled 2+2 audits cannot tell the distributions apart, while actual
-- triple name coincidences do. The pools are ranked in decreasing order.
private def left : Fin 4 → ℕ := ![3,1,1,1]
private def right : Fin 4 → ℕ := ![2,2,2,0]
private def sameSite (b : Fin 4) (i : Fin 4) := decide (i=0 ∨ i=b)
private def pairs (w : Fin 4 → ℕ) (b : Fin 4) := ∑ i : Fin 4, ∑ j : Fin 4,
  if sameSite b i=sameSite b j then w i*w j else 0
private def allThree (w : Fin 4 → ℕ) := ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
  if i=j ∧ j=k then w i*w j*w k else 0

example : (∀ b : Fin 4,b≠0 → pairs left b=pairs right b) ∧ allThree left=30 ∧
    allThree right=24 := by decide
