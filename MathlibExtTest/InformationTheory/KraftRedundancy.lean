/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.KraftRedundancy

open InformationTheory MeasureTheory Real

-- A complete length assignment has no normalization penalty.
example {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : PMF A) (l : A → ℕ) (h : (∑ x, ((2:ℝ) ^ l x)⁻¹) = 1) :
    ∃ q : PMF A, (∀ x, (q x).toReal = ((2:ℝ) ^ l x)⁻¹) ∧
      (∑ x, (p x).toReal * l x) = shannonEntropy p + (klDiv p.toMeasure q.toMeasure).toReal / log 2 := by
  simpa [h] using kraft_redundancy_identity p l
