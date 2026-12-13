/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntersectionsOfE8RootFramesThroughOneRootLine

import Mathlib

open MetaMathlibExt

example : ∃ f : Fin 135 → List (Fin 120), Function.Injective f := by
  obtain ⟨f, hf, _⟩ := intersections_of_e8_root_frames_through_one_root_line.2.2.2
  exact ⟨f, hf⟩
