/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.PNat.Notation

namespace PNat

/-- There is an injection of positive index pairs into positive indices with a uniform
bound `φ (i, j) ≤ C * i * j ^ 2`. The same injection serializes every family of probe
positions `h i j x` into a sequence whose entry at `φ (i, j)` is exactly `h i j x`.

Source: Martín Farach-Colton, Andrew Krapivin and William Kuszmaul,
*Optimal Bounds for Open Addressing Without Reordering*, FOCS 2024,
arXiv:2501.02305, Lemma 1. -/
theorem_wanted exists_injective_pairing_le_mul_sq :
    ∃ (φ : ℕ+ × ℕ+ → ℕ+) (C : ℕ),
      0 < C ∧ Function.Injective φ ∧
        (∀ i j : ℕ+, (φ (i, j) : ℕ) ≤ C * (i : ℕ) * (j : ℕ) ^ 2) ∧
        ∀ (X Y : Type*) (h : ℕ+ → ℕ+ → X → Y),
          ∃ s : ℕ+ → X → Y,
            ∀ (i j : ℕ+) (x : X), s (φ (i, j)) x = h i j x

end PNat
