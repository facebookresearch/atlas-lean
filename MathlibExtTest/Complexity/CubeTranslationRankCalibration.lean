/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeTranslationRankCalibration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (n : ℕ) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    let f := fun _ : BoolCube n => (7:ℝ)
    let b := fun x => 𝔼 z : BoolCube n,if f x<f (cubeMul z x) then (1:ℝ) else 0
    let e := fun x => 𝔼 z : BoolCube n,if f x=f (cubeMul z x) then (1:ℝ) else 0
    (𝔼 x,min 1 (max 0 ((a-b x)/e x)))=a ∧ ∀ x,e x=1 := by
  intro f b e; exact ⟨(cube_translation_rank_calibration f a ha).2.1,fun x => by simp [e,f]⟩
