/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BigBangAncestralReconstruction

open Phylogenetics.AncestralState Set

example : (∑ i : Fin 2, Real.cos (Real.pi * (fun _ : Fin 2 ↦ (0 : ℝ)) i) / (1 / 2)) /
    (2 : ℝ) ∉ Icc (-1 : ℝ) 1 := by
  have h := one_lt_boundedBrownian_correctedMean (k := 1) (fun _ ↦ 0)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  exact fun hm ↦ h.not_ge hm.2

-- Nonclosed transformed state range: no closest point in `(0, 1)` exists at zero.
example (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℝ → Ioo (0 : ℝ) 1, Measurable d ∧
      ∀ x (ρ : Ioo (0 : ℝ) 1), dist (d x : ℝ) ρ ≤ 2 * dist x ρ + 3 * δ := by
  letI : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  exact exists_measurable_score_decoder Subtype.val hδ
