/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BimatrixSymmetrization

/-! # Tests for the symmetrization of bimatrix games

* A symmetric Nash equilibrium of the symmetrization of a game with positive payoffs puts positive
  mass on the row strategies.
* Shifting the payoffs of matching pennies by `1` keeps its Nash equilibria.
-/

namespace MathlibExtTest.GameTheory.BimatrixSymmetrization

open Convexity
open MathlibExt.GameTheory.LemkeHowsonWanted (IsBimatrixNash IsSymmetricBimatrixNash)
open MathlibExt.GameTheory.BimatrixSymmetrization

-- A symmetric equilibrium of the symmetrization puts positive mass on the rows.
example (A B : Fin 2 → Fin 3 → ℝ) (hA : ∀ i j, 0 < A i j) (hB : ∀ i j, 0 < B i j)
    (z : StdSimplex ℝ (Fin 2 ⊕ Fin 3))
    (hz : IsSymmetricBimatrixNash (Sum.elim (fun i => Sum.elim (fun _ : Fin 2 => (0 : ℝ)) (A i))
      (fun j => Sum.elim (fun i => B i j) (fun _ : Fin 3 => (0 : ℝ)))) z) :
    0 < ∑ i, z.weights (.inl i) := by
  obtain ⟨x, -, a, -, ha, -, hx, -, -⟩ := (symmetrization_isBimatrixNash A B).1 hA hB |>.1 z hz
  simp only [hx, ← Finset.mul_sum, x.total_of_fintype, mul_one]
  exact ha

-- Shifting the payoffs by a constant keeps the Nash equilibria.
example (A B : Fin 2 → Fin 2 → ℝ) (x y : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash (fun i j => A i j + 1) (fun i j => B i j + 1) x y ↔ IsBimatrixNash A B x y :=
  (symmetrization_isBimatrixNash A B).2.2 1 x y

end MathlibExtTest.GameTheory.BimatrixSymmetrization
