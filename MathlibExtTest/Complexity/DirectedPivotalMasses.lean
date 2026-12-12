/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DirectedPivotalMasses
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (i : Fin n) :
    (𝔼 x, if f x=1 ∧ f (flipCoord x i)≠f x then (1:ℝ) else 0)=
    (𝔼 x, if f x= -1 ∧ f (flipCoord x i)≠f x then (1:ℝ) else 0) :=
  ((directed_pivotal_masses f hf 1 (Or.inl rfl)).2.1 i).trans
    ((directed_pivotal_masses f hf (-1) (Or.inr rfl)).2.1 i).symm
