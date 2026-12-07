/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.SupervisedPCA
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

namespace WantedExt.Biology.SupervisedPCAWanted

open Matrix Matrix.SupervisedPCA

/-- Supervised principal component analysis maximizes the projected linear-kernel HSIC.
For real feature-by-cell data `X`, symmetric response kernel `L`, and centering matrix
`H = I - (1 / n) e eᵀ`, the feature matrix is `Q = X H L H Xᵀ` and the projected
kernel is `K = (Uᵀ X)ᵀ (Uᵀ X)`. The score equals `tr(Uᵀ Q U) / (n - 1)²`.
Given a full orthonormal eigenbasis `V` with eigenvalues `eigenvalues` in nonincreasing order,
the maximum of `tr(Uᵀ Q U)` over `Uᵀ U = I_d` is the sum of the first `d` eigenvalues,
attained by the first `d` columns of `V`. A strict cutoff gap makes every optimizer
a right orthogonal rotation of that frame. If `L` is positive semidefinite, so is `Q`,
and every eigenvalue is nonnegative.

The sample-size condition `1 < n` makes the empirical HSIC normalization nonzero;
`d ≤ p` permits an orthonormal projection, including `d = p` and the empty frame.
Eigenvalues are indexed from zero, so the cutoff gap is `eigenvalues (d - 1) > eigenvalues d` and is
asserted only when `0 < d < p`. Subtraction in the normalization is over the reals.

Sources: Y. Hao et al., "Integrated analysis of multimodal single-cell data",
Cell 184 (2021), 3573–3587, STAR Methods, "Supervised principal component analysis
for multimodal data", https://doi.org/10.1016/j.cell.2021.04.048;
E. Barshan, A. Ghodsi, Z. Azimifar and M. Zolghadri Jahromi, "Supervised principal
component analysis: visualization, classification and regression on subspaces
and submanifolds", Pattern Recognition 44 (2011), 1357–1371,
https://doi.org/10.1016/j.patcog.2010.12.015. -/
public theorem_wanted hsic_maximization (n p d : ℕ) (hn : 1 < n) (hd : d ≤ p)
    (X : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsSymm) (eigenvalues : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (horder : Antitone eigenvalues) (hV : Vᵀ * V = 1)
    (heigen : featureMatrix X L * V = V * diagonal eigenvalues) :
    let Q := featureMatrix X L
    let Ustar := V.submatrix id (Fin.castLE hd)
    Q.IsSymm ∧
    (∀ U : Matrix (Fin p) (Fin d) ℝ, Uᵀ * U = 1 →
      hsic (linearKernel X U) L = (Uᵀ * Q * U).trace / ((n : ℝ) - 1) ^ 2) ∧
    (∀ U : Matrix (Fin p) (Fin d) ℝ, Uᵀ * U = 1 →
      (Uᵀ * Q * U).trace ≤ ∑ j : Fin d, eigenvalues (j.castLE hd)) ∧
    (Ustarᵀ * Ustar = 1 ∧
      (Ustarᵀ * Q * Ustar).trace = ∑ j : Fin d, eigenvalues (j.castLE hd)) ∧
    (∀ (hd₀ : 0 < d) (hdp : d < p),
      eigenvalues ⟨d, hdp⟩ < eigenvalues ⟨d - 1, Nat.lt_of_le_of_lt (Nat.sub_le d 1) hdp⟩ →
      ∀ U : Matrix (Fin p) (Fin d) ℝ, Uᵀ * U = 1 →
        (Uᵀ * Q * U).trace = (∑ j : Fin d, eigenvalues (j.castLE hd)) →
        ∃ R : orthogonalGroup (Fin d) ℝ, U = Ustar * R.val) ∧
    (L.PosSemidef → Q.PosSemidef ∧ ∀ j : Fin p, 0 ≤ eigenvalues j)

end WantedExt.Biology.SupervisedPCAWanted
