/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CentrosymmetricMarkovLog

/-! # Same-index cross-half transitions -/

@[expose] public section

open Matrix Phylogenetics.Centrosymmetric ProbabilityTheory

example (v : ℝ) :
    IsRateMatrix (substitutionMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) (of fun _ _ => v)) ↔
      v ≤ 0 := by
  rw [isRateMatrix_iff]
  constructor
  · rintro ⟨_, _, h⟩
    simpa using h 0 0
  · intro h
    exact ⟨⟨by simp, by simp⟩, fun i j hn => (hn (Subsingleton.elim i j)).elim, by simpa⟩
