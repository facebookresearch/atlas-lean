/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PosDef.InhomogeneousMinimum

open Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

-- The distance to `ℤ^g` unfolds to the infimum of `‖x - m‖_Y = √(ᵗ(x - m) Y (x - m))`.
example (hY : Y.PosDef) (x : Fin g → ℝ) :
    hY.intLatticeDist x = ⨅ m : Fin g → ℤ, √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m)) :=
  rfl

-- The inhomogeneous minimum unfolds to the supremum of the distance.
example (hY : Y.PosDef) : hY.inhomogeneousMinimum = ⨆ x : Fin g → ℝ, hY.intLatticeDist x :=
  rfl

-- `0 ≤ ψ_Y(x) ≤ ‖x - m‖_Y` for every integral `m`.
example (hY : Y.PosDef) (x : Fin g → ℝ) (m : Fin g → ℤ) :
    0 ≤ hY.intLatticeDist x ∧
      hY.intLatticeDist x ≤ √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m)) :=
  ⟨hY.intLatticeDist_nonneg x, hY.intLatticeDist_le x m⟩

-- At a lattice point the distance is `0`.
example (hY : Y.PosDef) (m : Fin g → ℤ) : hY.intLatticeDist (Int.cast ∘ m) = 0 :=
  le_antisymm ((hY.intLatticeDist_le _ m).trans_eq (by simp))
    (hY.intLatticeDist_nonneg _)

-- `ψ_Y(x) ≤ μ(Y) ≤ √(∑ᵢ ∑ⱼ |Y i j|)` and `0 ≤ μ(Y)`.
example (hY : Y.PosDef) (x : Fin g → ℝ) :
    hY.intLatticeDist x ≤ hY.inhomogeneousMinimum ∧
      hY.inhomogeneousMinimum ≤ √(∑ i, ∑ j, |Y i j|) ∧ 0 ≤ hY.inhomogeneousMinimum :=
  ⟨hY.intLatticeDist_le_inhomogeneousMinimum x, hY.inhomogeneousMinimum_le_sqrt,
    hY.inhomogeneousMinimum_nonneg⟩

-- The characterizing bounds of the infimum and the supremum.
example (hY : Y.PosDef) (x : Fin g → ℝ) (c : ℝ)
    (h : ∀ m : Fin g → ℤ, c ≤ √((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m))) :
    c ≤ hY.intLatticeDist x :=
  hY.le_intLatticeDist h

example (hY : Y.PosDef) (c : ℝ) (h : ∀ x : Fin g → ℝ, hY.intLatticeDist x ≤ c) :
    hY.inhomogeneousMinimum ≤ c :=
  hY.inhomogeneousMinimum_le h
