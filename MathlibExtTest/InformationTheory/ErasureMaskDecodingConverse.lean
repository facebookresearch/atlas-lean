/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ErasureMaskDecodingConverse

open InformationTheory Finset

-- Two equiprobable messages and no visible symbols force error at least one half.
example (n : ℕ) (E : (s : Finset (Fin n)) → Fin 2 → (s → Bool) → ℝ)
    (D : (s : Finset (Fin n)) → (s → Bool) → Fin 2 → ℝ)
    (ep : ∀ s i y, 0 ≤ E s i y) (en : ∀ s i, ∑ y, E s i y = 1)
    (dp : ∀ s y i, 0 ≤ D s y i) (dn : ∀ s y, ∑ i, D s y i = 1) :
    1 / 2 ≤ 1 - (∑ i, ∑ y, E ∅ i y * D ∅ y i) / 2 := by
  have h := (erasure_mask_decoding_converse 2 n (by decide) 1 (by norm_num) E D ep en dp dn).1 ∅
  norm_num at h ⊢; exact h
