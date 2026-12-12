/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.ContiguousWitnessReuseOptimum
public meta import MathlibExt.Complexity.ContiguousWitnessReuseOptimum

open WitnessRuns
private def s : List (Finset Bool) := [{true},{true,false},{false}]
example : Cover s 2 := Cover.cons (s:=[{true},{true,false}]) (by decide) ⟨true,by simp⟩
  (Cover.cons (s:=[{false}]) (by decide) ⟨false,by simp⟩ Cover.nil)
example : ¬Common s := by
  rintro ⟨b,h⟩; have l := h {true} (by simp [s]); have r := h {false} (by simp [s])
  cases b <;> simp_all
