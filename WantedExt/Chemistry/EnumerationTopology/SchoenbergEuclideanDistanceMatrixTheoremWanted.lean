/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Schoenberg's Euclidean distance matrix theorem -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

/-- `D` is a Euclidean distance matrix in dimension `r`: `D i j = ‖xᵢ - xⱼ‖²` for some points. -/
def IsEDMInDim {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop :=
  ∃ x : Fin n → EuclideanSpace ℝ (Fin r), ∀ i j, D i j = ‖x i - x j‖ ^ 2

/-- The centering projection `J = I - n⁻¹ 𝟙𝟙ᵀ`. -/
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • Matrix.of (fun _ _ => (1 : ℝ))

/-- The doubly centered Gram matrix `G = -½ J D J` of `D`. -/
noncomputable def centeredGram {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (-(1 / 2 : ℝ)) • (centeringMatrix n * D * centeringMatrix n)

/-- Schoenberg. For `n ≥ 1` and symmetric `D` with zero diagonal: (1) `D` is an EDM iff `G ⪰ 0`;
(2) then the minimal dimension is `rank G ≤ n - 1`; (3) if `G = Y Yᵀ`, the rows of `Y` realize
`D`, are centered, and for `r = rank G` every realization in `ℝʳ` is an isometric image of them;
(4) `D` is an EDM iff `uᵀ D u ≤ 0` whenever `∑ uᵢ = 0`.

Source: I. J. Schoenberg, *Remarks to Maurice Fréchet's article “Sur la définition axiomatique
d'une classe d'espace distanciés vectoriellement applicable sur l'espace de Hilbert”*, Ann. of
Math. 36 (1935), 724–732, https://doi.org/10.2307/1968654. -/
public theorem_wanted schoenberg_euclidean_distance_matrix :
    ∀ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → D.IsSymm → (∀ i, D i i = 0) →
      ((∃ r, IsEDMInDim D r) ↔ (centeredGram D).PosSemidef) ∧
      ((centeredGram D).PosSemidef → IsEDMInDim D (centeredGram D).rank ∧
        (∀ r, IsEDMInDim D r → (centeredGram D).rank ≤ r) ∧ (centeredGram D).rank ≤ n - 1) ∧
      (∀ (r : ℕ) (Y : Matrix (Fin n) (Fin r) ℝ), centeredGram D = Y * Y.transpose →
        (∀ i j, D i j = ∑ k, (Y i k - Y j k) ^ 2) ∧ (∑ i, Y i = 0) ∧
        (r = (centeredGram D).rank → ∀ x : Fin n → EuclideanSpace ℝ (Fin r),
          (∀ i j, D i j = ‖x i - x j‖ ^ 2) →
          ∃ φ : EuclideanSpace ℝ (Fin r) ≃ᵢ EuclideanSpace ℝ (Fin r),
            ∀ i, x i = φ ((EuclideanSpace.equiv (Fin r) ℝ).symm (Y i)))) ∧
      ((∃ r, IsEDMInDim D r) ↔
        ∀ u : Fin n → ℝ, ∑ i, u i = 0 → dotProduct u (D.mulVec u) ≤ 0)

end WantedExt.Chemistry.EnumerationTopology
