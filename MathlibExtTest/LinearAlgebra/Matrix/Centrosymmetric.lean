/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.Centrosymmetric

/-! # Fourier reconstruction in the smallest nonempty even order -/

@[expose] public section

open Matrix Matrix.Centrosymmetric

example (x y : ℝ) :
    ofBlocks (of fun _ _ : Fin 1 => x) (of fun _ _ : Fin 1 => y) (.inl 0) (.inr 0) =
      (x - y) / 2 := rfl

example (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ L, (∀ i j, L (reflect i) (reflect j) = L i j) ∧
      NormedSpace.exp L = ofBlocks (NormedSpace.exp X) (NormedSpace.exp Y) :=
  (exists_log_iff _ _).2 ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩
