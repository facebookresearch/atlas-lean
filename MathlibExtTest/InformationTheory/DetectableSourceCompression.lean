/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DetectableSourceCompression

open scoped ENNReal

-- With no bits there is one message and it must announce failure on the infinite alphabet.
example (p : PMF ℕ) (h : Antitone p) :
    IsLeast {r : ℝ≥0∞ | ∃ (f : ℕ → Fin 1) (g : Fin 1 → Option ℕ),
      (∀ n, g (f n) = some n ∨ g (f n) = none) ∧ r = p.toMeasure {n | g (f n) = none}} 1 := by
  simpa using (InformationTheory.optimal_detectable_compression p h 0).1
